module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Core
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

/-- Replacing a trail by one with the same distance map preserves every continuation. -/
private theorem transport {t u : Trail} (e : t.distance = u.distance)
    (c : GuardedLoops.Slots.Cursor) (p : Tree) :
    numericAt t c p = numericAt u c p ∧ instructionsAt t c p = instructionsAt u c p ∧
      largestAt t p = largestAt u p := by
  induction p generalizing t u c with
  | step | exit => simp [numericAt, instructionsAt, largestAt, e]
  | before i p ih =>
    obtain ⟨a, b, d⟩ := ih e c
    simp only [numericAt, instructionsAt, largestAt, e, a, b, d, and_self]
  | op a p ih =>
    obtain ⟨a, b, d⟩ := ih e (GuardedLoops.Slots.advance c a)
    simp only [numericAt, instructionsAt, largestAt, a, b, d, and_self]
  | nest q p iq ip | bare q p iq ip =>
    have w : (Trail.wrapped t).distance = (Trail.wrapped u).distance := by
      funext i
      cases i <;> simp [Trail.distance, e]
    have b : (Trail.bare t).distance = (Trail.bare u).distance := by
      funext i
      simp [Trail.distance, e]
    obtain ⟨x, y, z⟩ := ip e (GuardedLoops.Slots.leave c (finish c q.layout))
    simp only [numericAt, instructionsAt, largestAt, iq w c, iq b c, x, y, z, and_self]

theorem uniform (c : GuardedLoops.Slots.Cursor) (p : Tree) :
    numericAt (.wrapped .base) c p = numeric c p ∧
    instructionsAt (.wrapped .base) c p = instructions c p ∧
      largestAt (.wrapped .base) p = largest p := by
  apply transport
  funext i
  cases i <;> simp [Trail.distance, jump, Nat.mul_add, Nat.add_assoc]

theorem optional {n p} (g : RequiredExits n p) : Scoped n p := by
  induction p generalizing n with
  | exit => exact g
  | step => trivial
  | before => exact g.elim
  | op _ _ ih => exact ih g
  | bare _ _ iq ip | nest _ _ iq ip => exact ⟨iq g.1, ip g.2⟩

theorem required {n p} (g : Scoped n p) (h : p.exitLast) : RequiredExits n p := by
  induction p generalizing n with
  | exit => exact g
  | before | step => exact h.elim
  | op _ _ ih => exact ih g h
  | bare _ _ iq ip | nest _ _ iq ip => exact ⟨iq g.1 h.1, ip g.2 h.2⟩

theorem oldTerminals {n p} (g : RequiredExits n p) : p.exitLast ↔ 0 < n := by
  induction p generalizing n with
  | before => exact g.elim
  | step => simp [Tree.exitLast, show n = 0 from g]
  | exit i => exact ⟨fun _ => Nat.lt_of_le_of_lt (Nat.zero_le i) g, fun _ => trivial⟩
  | op _ _ ih => exact ih g
  | bare q p iq ip | nest q p iq ip => simp [Tree.exitLast, iq g.1, ip g.2]

theorem layoutPlan (q : Plan) : (fromPlan q).layout = q := by
  induction q <;> simp_all [Tree.layout, fromPlan]

private theorem admittedPlan (q : Plan) : Scoped 1 (fromPlan q) := by
  induction q <;> simp_all [Scoped, ScopedWith, fromPlan]

private theorem bound (q : Plan) (t : Trail) :
    largestAt t (fromPlan q) = t.distance 0 + 2 * depth q := by
  induction q generalizing t with
  | exit => rfl
  | op a p ih => exact ih t
  | child q p iq ip =>
    simp only [fromPlan, largestAt, iq, ip, Trail.distance, depth]
    omega

private theorem embedPlan (q : Plan) (t : Trail) (c : GuardedLoops.Slots.Cursor) :
    instructionsAt t c (fromPlan q) = coreArm c (t.distance 0) q := by
  induction q generalizing t c <;> simp_all [fromPlan, instructionsAt, coreArm, Trail.distance, layoutPlan]

theorem bareAgreement (m : Silmaril.Wasm.Module) (q : Plan) :
    inverse? m = some q ↔ recover m = some (fromPlan q) := by
  rw [GuardedLoops.inverse_iff, exactCore]
  have fits : Limits (fromPlan q) ↔ Fits q := by
    simp [GuardedLoops.Exits.Limits, Fits, largest, bound, layoutPlan, Trail.distance, jump]
  have eq : core (fromPlan q) = moduleCore q := by
    simp [core, coreCode, moduleCore, instructions, embedPlan, layoutPlan, Trail.distance, jump]
  simp [admittedPlan, fits, eq]

theorem overlap {m p} (h : recover m = some p) :
    inverse? m = if fromPlan p.layout = p then some p.layout else none := by
  split
  · rename_i eq
    apply (bareAgreement ..).mpr
    rwa [eq]
  · rename_i ne
    cases e : inverse? m with
    | none => rfl
    | some q =>
      have f := (bareAgreement m q).mp e
      have eq : p = fromPlan q := Option.some.inj (h.symm.trans f)
      simp [eq, layoutPlan] at ne

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
