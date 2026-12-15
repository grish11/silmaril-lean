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
  | step => simp [numericAt, updateOnly, recognizeAt]
  | exit i => simp [numericAt, terminal, recognizeAt, Tree.prependExit, (locateExact t n _ i).mpr ⟨g, rfl⟩]
  | before i p ih =>
    simp [numericAt, recognizeAt, (locateExact t n _ i).mpr ⟨g.1, rfl⟩, ih h g.2.2, Tree.prependExit, g.2.1]
  | op a p ih =>
    simp [numericAt, pair, recognizeAt, identifies a c h, ih (Slots.nextValid c h a).1 g]
  | nest q p iq ip | bare q p iq ip =>
    simp [numericAt, enclose, wrap, recognizeAt, iq h g.1, ip (kept h (validEnd h q.layout).2) g.2]

theorem soundTree {t : Trail} (c : Cursor) (n : Nat) (ts : List BInstr) (p : Tree)
    (h : recognizeAt t c n ts = some p) : Scoped n p ∧ ts = numericAt t c p := by
  fun_induction recognizeAt t c n ts generalizing p <;> simp_all [Option.bind_eq_some_iff]
  · rename_i ih
    obtain ⟨i, hi, q, hq, rfl⟩ := h
    obtain ⟨s, rfl⟩ := (locateExact ..).mp hi
    obtain ⟨g, rfl⟩ := ih q hq
    unfold Tree.prependExit
    split
    · subst q; exact ⟨s, rfl⟩
    · rename_i ne; exact ⟨⟨s, ne, g⟩, rfl⟩
  · cases h; exact ⟨trivial, rfl⟩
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

theorem stepOnly (t : Trail) (c : Cursor) (n a : Nat) :
    recognizeAt t c n (updateOnly a) = some .step ↔ a = c.active := by
  simp [recognizeAt, updateOnly]

theorem exitTo (t : Trail) (c : Cursor) (n a d i : Nat) :
    recognizeAt t c n (terminal a d) = some (.exit i) ↔ a = c.active ∧ i < n ∧ d = t.distance i := by
  by_cases h : a = c.active <;> simp [recognizeAt, terminal, h, Tree.prependExit, Option.bind_eq_some_iff, locateExact]

theorem noTarget (t : Trail) (c : Cursor) (a d : Nat) :
    recognizeAt t c 0 (terminal a d) = none := by
  have h : t.locate 0 d = none := by
    cases e : t.locate 0 d with
    | none => rfl
    | some i => exact (Nat.not_lt_zero i ((locateExact ..).mp e).1).elim
  simp [recognizeAt, terminal, h]

theorem embedding {t : Trail} {r c} (p : Tree) (h : Within r c p.layout) (hf : 2 + r ≤ 2 ^ 32)
    (hd : largestAt t p < 2 ^ 32) :
    toTargetInstrs (instructionsAt t c p) = .ok (numericAt t c p) := by
  induction p generalizing t c with
  | step =>
    simp [numericAt, instructionsAt, updateOnly, coreUpdate, toTargetInstrs, toTargetInstr, bind, Except.bind,
      valIdx (Nat.lt_of_lt_of_le h.active hf)]
    exact ⟨rfl, rfl, rfl⟩
  | before i p ih =>
    simp only [largestAt, max_lt_iff] at hd
    have j : (labelIdx (t.distance i)).toNat = t.distance i := Nat.mod_eq_of_lt hd.1
    simp [instructionsAt, numericAt, toTargetInstrs, toTargetInstr, bind, Except.bind, j, ih h hd.2]
    rfl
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

theorem projection (w : Root) (p : Tree) (fits : Limits p) : toCoreModule (payload p w) = .ok (core p w, {}) := by
  apply (toCoreModule_eq_ok ..).mpr
  have h := embedding p (whole p.layout) fits.1 fits.2
  conv at h => lhs; cbv
  have ht : (List.replicate (count p.layout) RoundTrip.i32).map toTargetVal =
      List.replicate (count p.layout) .i32 := by rw [List.map_replicate]; rfl
  conv at ht => lhs; cbv
  cases w <;> cbv <;> erw [h] <;> cbv <;> erw [ht]

theorem exactRoot (m : Silmaril.Wasm.Module) (w : Root) (xs : Tree) :
    recoverRoot m = some (w, xs) ↔ Scoped w.arity xs ∧ Limits xs ∧ m = core xs w := by
  constructor
  · intro h
    unfold recoverRoot at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨v, ts⟩, _, ys, g, h⟩ := h
    split at h <;> try contradiction
    rename_i eq
    cases h
    exact ⟨(soundTree _ _ _ _ g).1, eq.1, (Bridge.moduleEq_iff ..).mp eq.2⟩
  · rintro ⟨g, hf, rfl⟩
    have h : Bridge.toTarget (core xs w) = .ok (payload xs w) := (Bridge.toCoreModule_eq_ok ..).mp (projection w xs hf)
    have cut := readsTree (t := .base) xs Slots.initial g
    cases w <;> simp [recoverRoot, Except.toOption, h, payload, codeOf, outer?, enclose, wrap, cut, Bridge.moduleEq_iff, hf]

theorem selects (w : Root) (m : Silmaril.Wasm.Module) (p : Tree) :
    readRoot w m = some p ↔ recoverRoot m = some (w, p) := by
  simp [readRoot, Option.bind_eq_some_iff]

theorem exactCore (m : Silmaril.Wasm.Module) (xs : Tree) :
    recover m = some xs ↔ Scoped 1 xs ∧ Limits xs ∧ m = core xs :=
  (selects ..).trans (exactRoot ..)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
