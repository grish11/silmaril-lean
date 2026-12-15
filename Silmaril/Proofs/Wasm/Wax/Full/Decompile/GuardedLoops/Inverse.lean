module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open Target
open GuardedLoops.Slots (Cursor Op classify edge advance leave)

private theorem identifies (a : Op) (c : Cursor) (h : c.Valid) :
    classify c (edge c a) = some a := by
  cases a <;> simp_all [classify, Cursor.Valid, Cursor.next, edge] <;> omega

private theorem identifiesOnly {a c p} (h : classify c p = some a) : p = edge c a := by
  unfold classify at h
  repeat' split at h
  all_goals cases h
  all_goals assumption

theorem reads (p : Plan) {c : Cursor} (d : Nat) (h : c.Valid) : readArm c d (arm c d p) = some p := by
  induction p generalizing c d with
  | exit => simp [arm, terminal, readArm]
  | op a p ih =>
    simp [arm, GuardedLoops.Slots.pair, readArm, identifies a c h, ih d (Slots.nextValid c h a).1]
  | child q p iq ip =>
    simp [arm, wrap, readArm, iq _ h, ip _ (kept h (validEnd h q).2)]

theorem sound (c : Cursor) (d : Nat) (ts : List BInstr) (p : Plan) (h : readArm c d ts = some p) :
    ts = arm c d p := by
  fun_induction readArm c d ts generalizing p <;> simp_all [Option.bind_eq_some_iff]
  · subst p; rfl
  · rename_i c d i j ts ih
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have e := identifiesOnly ha
    rw [arm, ← e, ← ih a b hb]
    rfl
  · rename_i _ iq ip
    obtain ⟨q, hq, b, hb, rfl⟩ := h
    rw [arm, ← iq q hq, ← ip q b hb]
    rfl

section

theorem valIdx {i : Nat} (h : i < 2 ^ 32) : (GuardedLoops.Slots.idx i).toNat = i := Nat.mod_eq_of_lt h

open Target Bridge
open GuardedLoops.Slots (corePair pair)

theorem embed {r c d} (p : Plan) (h : Within r c p) (hf : 2 + r ≤ 2 ^ 32)
    (hd : d + 2 * depth p < 2 ^ 32) :
    toTargetInstrs (coreArm c d p) = .ok (arm c d p) := by
  induction p generalizing c d with
  | exit =>
    have j : (labelIdx d).toNat = d := Nat.mod_eq_of_lt (by omega)
    simp [coreArm, tailCode, arm, terminal, toTargetInstrs, toTargetInstr, bind, Except.bind,
      valIdx (Nat.lt_of_lt_of_le h.active hf), j]
    repeat' constructor
  | op a p ih =>
    simp [coreArm, arm, corePair, pair, toTargetInstrs, toTargetInstr, bind, Except.bind,
      valIdx (Nat.lt_of_lt_of_le h.pair.1 hf), valIdx (Nat.lt_of_lt_of_le h.pair.2 hf),
      ih h.op hd]
  | child q p iq ip =>
    simp only [depth] at hd
    have hq := iq (d := d + 2) h.inner (by omega)
    have hp := ip (d := d) h.rest (by omega)
    simp [coreArm, arm, GuardedLoops.frame, wrap, toTargetInstrs, toTargetInstr, bind, Except.bind,
      valIdx (Nat.lt_of_lt_of_le h.active hf), hq, hp]
    rfl

attribute [local cbv_opaque] arm coreArm count List.replicate
set_option maxRecDepth 8192

theorem project (p : Plan) (fits : Fits p) : toCoreModule (target p) = .ok (moduleCore p, {}) := by
  apply (toCoreModule_eq_ok ..).mpr
  have h := embed p (whole p) fits.1 fits.2
  conv at h => lhs; cbv
  cbv
  erw [h]
  have ht : (List.replicate (count p) RoundTrip.i32).map toTargetVal =
      List.replicate (count p) .i32 := by rw [List.map_replicate]; rfl
  conv at ht => lhs; cbv
  cbv
  erw [ht]

end

theorem inverse (m : Silmaril.Wasm.Module) (xs : Plan) :
    inverse? m = some xs ↔ Fits xs ∧ m = moduleCore xs := by
  constructor
  · intro h
    unfold inverse? at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ys, _, h⟩ := h
    split at h <;> try contradiction
    rename_i eq
    cases h
    exact ⟨eq.1, (Bridge.moduleEq_iff ..).mp eq.2⟩
  · rintro ⟨hf, rfl⟩
    have h : Bridge.toTarget (moduleCore xs) = .ok (target xs) :=
      (Bridge.toCoreModule_eq_ok ..).mp (project xs hf)
    have cut := reads xs 2 Slots.initial
    simp [inverse?, Except.toOption, h, target, GuardedLoops.code, wrap, cut, Bridge.moduleEq_iff, hf]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
