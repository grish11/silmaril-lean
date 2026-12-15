module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Core
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Trail
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open GuardedLoops.Slots (Cursor advance leave pair start corePair)
open Bridge Target

theorem readsTree {t : Trail} (p : Tree) {c : Cursor} {n} (h : c.Valid) (g : Scoped n p) :
    recognizeAt t c n (numericAt t c p) = some p := by
  induction p generalizing t c n with
  | exit i => simp [numericAt, terminal, recognizeAt, (locateExact t n _ i).mpr ⟨g, rfl⟩]
  | op a p ih =>
    simp [numericAt, pair, recognizeAt, identifies a c h, ih (Slots.nextValid c h a).1 g]
  | nest q p iq ip | bare q p iq ip =>
    simp [numericAt, enclose, wrap, recognizeAt, iq h g.1, ip (kept h (validEnd h q.layout).2) g.2]

theorem soundTree {t : Trail} (c : Cursor) (n : Nat) (ts : List BInstr) (p : Tree)
    (h : recognizeAt t c n ts = some p) : Scoped n p ∧ ts = numericAt t c p := by
  fun_induction recognizeAt t c n ts generalizing p <;> simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  · obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨s, rfl⟩ := (locateExact ..).mp hi
    exact ⟨s, rfl⟩
  · rename_i c n i j ts ih
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨s, e⟩ := ih a b hb
    refine ⟨s, ?_⟩
    rw [numericAt, ← identifiesOnly ha, ← e]; rfl
  all_goals
    rename_i _ iq ip
    obtain ⟨q, hq, b, hb, rfl⟩ := h
    obtain ⟨s, e⟩ := iq q hq
    obtain ⟨u, f⟩ := ip q b hb
    refine ⟨⟨s, u⟩, ?_⟩
    rw [numericAt, ← e, ← f]; rfl

theorem embedding {t : Trail} {r c} (p : Tree) (h : Within r c p.layout) (hf : 2 + r ≤ 2 ^ 32)
    (hd : largestAt t p < 2 ^ 32) :
    toTargetInstrs (instructionsAt t c p) = .ok (numericAt t c p) := by
  induction p generalizing t c with
  | exit i => exact embed (d := t.distance i) .exit h hf hd
  | op a p ih =>
    simp [instructionsAt, numericAt, corePair, pair, toTargetInstrs, toTargetInstr, bind, Except.bind,
      valIdx (Nat.lt_of_lt_of_le h.pair.1 hf), valIdx (Nat.lt_of_lt_of_le h.pair.2 hf), ih h.op hd]
  | nest q p iq ip | bare q p iq ip =>
    simp only [largestAt, max_lt_iff] at hd
    simp [instructionsAt, numericAt, GuardedLoops.frame, enclose, wrap, toTargetInstrs, toTargetInstr,
      bind, Except.bind, valIdx (Nat.lt_of_lt_of_le h.active hf), iq h.inner hd.1, ip h.rest hd.2]
    rfl

attribute [local cbv_opaque] numericAt instructionsAt Tree.layout count List.replicate
set_option maxRecDepth 8192

theorem projection (p : Tree) (fits : Limits p) : toCoreModule (payload p) = .ok (core p, {}) := by
  apply (toCoreModule_eq_ok ..).mpr
  have h := embedding p (whole p.layout) fits.1 fits.2
  conv at h => lhs; cbv
  cbv
  erw [h]
  have ht : (List.replicate (count p.layout) RoundTrip.i32).map toTargetVal =
      List.replicate (count p.layout) .i32 := by rw [List.map_replicate]; rfl
  conv at ht => lhs; cbv
  cbv
  erw [ht]

theorem exactCore (m : Silmaril.Wasm.Module) (xs : Tree) :
    recover m = some xs ↔ Scoped 1 xs ∧ Limits xs ∧ m = core xs := by
  constructor
  · intro h
    unfold recover at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ys, g, h⟩ := h
    split at h <;> try contradiction
    rename_i eq
    cases h
    exact ⟨(soundTree _ _ _ _ g).1, eq.1, (Bridge.moduleEq_iff ..).mp eq.2⟩
  · rintro ⟨g, hf, rfl⟩
    have h : Bridge.toTarget (core xs) = .ok (payload xs) := (Bridge.toCoreModule_eq_ok ..).mp (projection xs hf)
    have cut := readsTree (t := .base) xs Slots.initial g
    simp [recover, Except.toOption, h, payload, codeOf, enclose, wrap, cut, Bridge.moduleEq_iff, hf]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
