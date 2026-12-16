module

public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Compare
public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Outcomes
public import Silmaril.SSA.TypedCompleteness.Permissive.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.ChainEquations.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains (Chain)
open Exchange.Proofs (R X V)

variable {r s : R N Γ A} {L : LTyR (model N) Γ (.arr A)} {P : Assn (model N) Γ} {ε δ : Fx}

theorem match_iff (hr : Chain r) (hs : Chain s) (γ : (model N).env Γ) (w : Heap N) :
    Match r s γ ↔ (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w := by
  refine ⟨fun hm => ?_, of_out hr hs⟩
  let P := Assn.pure (Match r s) (fun π _ h => match_perm π h)
  have h := compare (P := P) hr hs (fun _ h => h.choose_spec)
  exact (Existing.Proofs.sound h).2.2 γ w hm _ _ (join_emp w)

theorem derive (hr : Chain r) (hs : Chain s)
    (tr : Der (specs N) (effects N) (.reg .part L r P ε))
    (ts : Der (specs N) (effects N) (.reg .part L s P δ))
    (h : ∀ γ, (P.sat γ).Nonempty → Match r s γ) :
    Der (specs N) (effects N) (.eqReg L r s P) := by
  obtain ⟨t, rfl⟩ := asReal hr
  obtain ⟨u, rfl⟩ := asReal hs
  exact Permissive.change_exits tr ts (compare hr hs h)

private theorem of_valid (hr : Chain r) (hs : Chain s) (h : EqReg L r s P) :
    ∀ γ, (P.sat γ).Nonempty → Match r s γ :=
  fun γ ⟨w, hw⟩ => of_out hr hs (h.2.2 γ w hw _ _ (join_emp w))

theorem typed_iff (hr : Chain r) (hs : Chain s)
    (tr : Der (specs N) (effects N) (.reg .part L r P ε))
    (ts : Der (specs N) (effects N) (.reg .part L s P δ)) :
    EqReg L r s P ↔ Der (specs N) (effects N) (.eqReg L r s P) :=
  ⟨fun h => derive hr hs tr ts (of_valid hr hs h), fun h => Existing.Proofs.sound h⟩

theorem equation_iff (hr : Chain r) (hs : Chain s) :
    Der (specs N) (effects N) (.eqReg L r s P) ↔
      Chains.Uniform L r P ∧ Chains.Uniform L s P ∧ (∀ γ, (P.sat γ).Nonempty → Match r s γ) := by
  refine ⟨fun h => ⟨Chains.necessary_eq hr h, Chains.necessary_eq hs h.symmReg,
    of_valid hr hs (Existing.Proofs.sound h)⟩, ?_⟩
  rintro ⟨ht, hu, hm⟩
  cases L
  exact derive hr hs ((Chains.typing_iff hr).mpr ht) ((Chains.typing_iff hs).mpr hu) hm

theorem support_iff (hr : Chain r) (hs : Chain s) {k : ℕ}
    (hk : ∀ γ w, w ∈ P.sat γ → ((supp γ ∪ supp w) \ w.dom).card ≤ k) :
    EqReg L r s P ↔ Der (specs N) (effects N) (.eqReg L r s P) := by
  refine ⟨fun h => (equation_iff hr hs).mpr ⟨?_, ?_, of_valid hr hs h⟩, fun h => Existing.Proofs.sound h⟩
  · exact ⟨k, fun γ w hw => Chains.of_support hr h.1.typ hw (hk γ w hw)⟩
  · exact ⟨k, fun γ w hw => Chains.of_support hs h.2.1.typ hw (hk γ w hw)⟩

end SSA.TypedCompleteness.ChainEquations.Proofs
