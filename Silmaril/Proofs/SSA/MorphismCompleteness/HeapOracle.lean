module

public import Silmaril.SSA.MorphismCompleteness.Thms
public import Silmaril.SSA.AllocationFreshness.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms

/-!
# The typing premise of Neel Krishnaswami's (Ext) on the standard heap

New consequences of the allocation bound and the sequential S8 theorem.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Proofs

open _root_.SSA Ref Std AllocationFreshness
open AssertionCompleteness (realize)
open HeapTypicality (effects)
open Conservativity.Sequential (embed)
open RestrictiveExits.Sequential (Admits)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {E : EffAlg (model N)} {sg : Specs (model N)} {L : LTyR (model N) Γ l}
    {P : Assn (model N) Γ} {r s : Reg sig Γ l}

/-- S8's specification-based backwards calculation, applied independently to
both programs, gives the exact extra conditions on a valid real equation. -/
theorem standard_iff :
    ExtReg (specs N) (effects N) L (embed (model N) r) (embed (model N) s) P ↔
      (∃ B, Admits (specs N) B L (embed (model N) r) P) ∧
      (∃ B, Admits (specs N) B L (embed (model N) s) P) ∧
      EqReg L (embed (model N) r) (embed (model N) s) P := by
  rw [extReg_iff (Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim))]
  exact and_congr RestrictiveExits.Sequential.reg_iff
    (and_congr RestrictiveExits.Sequential.reg_iff Iff.rfl)

/-- A single typing suffices if there is already an unrefined equation.
Here S8 even gives the original derivation without (Ext). -/
theorem standard_of_LEqv (eq : LEqv r s) (d : Typed (specs N) E L (embed (model N) r) P) :
    ExtReg (specs N) (effects N) L (embed (model N) r) (embed (model N) s) P := by
  have src : RestrictiveExits.Sequential.Typed (specs N) E .part L r P := d
  obtain ⟨B, h⟩ := RestrictiveExits.Sequential.admits src
  exact standard_iff.mpr ⟨⟨B, h⟩, ⟨B, (RestrictiveExits.Sequential.admits_iff eq).mp h⟩,
    Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ a => a.elim)
      (RestrictiveExits.Sequential.lift_heap eq src)⟩

private def TypingBound : Judg (model N) E → Prop
  | .reg _ L t P _ => Bounded L t P
  | _ => True

private theorem typing_invariant (hs : sg.sp .alloc = allocSpec)
    (sound : ∀ {j}, Der sg E j → j.Valid) {j} (d : Der sg E j) : TypingBound j := by
  induction d with
  | op v e d _ =>
    exact action hs v e _ _ (fun γ w hw => (sound d).typ γ w hw.1)
  | opFresh v e _ d _ => exact action hs v e _ _ (sound d).typ
  | conseq _ h ih => exact mono ih h (fun _ _ => Set.Subset.rfl)
  | narrowReg _ h ih => exact mono ih (fun _ => Set.Subset.rfl) h.sound.1
  | or _ _ ih ih' => exact union ih ih'
  | exReg _ ih => exact hide ih
  | bot => exact fun _ _ _ _ _ => ⟨0, fun _ _ h => h.elim⟩
  | frameReg _ F ih => exact frame ih F
  | subEffectReg _ _ ih => exact ih
  | eqEffectReg _ _ _ ih _ _ => exact ih
  | thenReg _ δ ih =>
    exact mono ih (fun _ => Set.Subset.rfl) (fun γ a => by rw [LTyR.at_seq])
  | roInv d hr F' F δ _ => exact read_only (sound d) hr F' F (E.fx δ)
  | forgetReg _ ih => exact ih
  | app | let_ | letpair | case | abort | sletReg | inhale | exhale | observe | new
  | par | inhaleTotal | refillTotal | newInhaleTotal => intro v r eq; cases eq
  | _ => exact True.intro


/-- Unlike the bound on *equations*, the bound on *typings* survives any
sound equation table. In particular entries need no exception bound. -/
theorem typing_bound (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    {m : Mode} {ε : E.E Γ} {t : RTm (model N) Γ l .reg} (d : Der sg E (.reg m L t P ε)) :
    Bounded L t P := by
  exact typing_invariant hs sound d

/-- Even access to any sound region equations during typing cannot give
the missing typing at this exit. The allocation specification is fixed. -/
theorem no_final_ext (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    (γ : (model N).env Γ) {φ : Fx} {t : RTm (model N) Γ (.arr (.base .loc)) .reg} :
    ¬ ExtReg sg E (.arr _ unreferenced φ) (realize (model N) direct) t .top := by
  intro h
  exact not_uniform γ (direct_uniform (typing_bound hs sound h.left.choose_spec))

/-- For the original specifications neither an original proof nor a final
application of (Ext) suffices, even with the full semantic oracle. -/
theorem standard_gap (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ (Der (specs N) E (.eqReg L r s .top) ∨ ExtReg (specs N) E L r s .top) := by
  obtain ⟨v, no⟩ := counterexample E
  exact ⟨v, fun h => h.elim no (fun ext => not_typable (Γ := []) () ext.left.choose_spec)⟩

end Silmaril.SSA.MorphismCompleteness.Proofs
