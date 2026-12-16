module

public import Silmaril.SSA.TypedCompleteness.ChainEquations.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Allocate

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

variable {r : R N Γ A}

-- Induct over chains with the payload type fixed.
theorem induction {F : (Δ : Ctx sig) → R N Δ A → Prop} (h : Chain r)
    (ret : ∀ Γ (v : Tm sig .pure Γ A), F Γ (.app .stoup v))
    (alloc : ∀ Γ (v : V Γ) t, Chain t → F (X :: Γ) t → F Γ (.op .alloc v t)) : F Γ r := by
  have aux {Δ : Ctx sig} {l : sig.LTy} {t : RTm (model N) Δ l .reg}
      (ht : Chain t) (e : l = .arr A) : F Δ (cast (congrArg (fun l => RTm (model N) Δ l .reg) e) t) := by
    induction ht with
    | ret v => cases e; exact ret _ v
    | alloc v ht ih => cases e; exact alloc _ v _ ht (ih rfl)
  exact aux h rfl

theorem asReal (h : Chain r) : ∃ t : Reg sig Γ (.arr A), realize (model N) t = r := by
  refine induction (F := fun Γ r => ∃ t : Reg sig Γ (.arr A), realize (model N) t = r) h ?_ ?_
  · intro _ v; exact ⟨.app .stoup v, rfl⟩
  · intro _ v _ _ ih
    obtain ⟨t, rfl⟩ := ih
    exact ⟨.op .alloc v t, rfl⟩

theorem top_total (h : Chain r) :
    Der (specs N) (effects N) (.reg .tot (.arr A .top .one) r .top Fx.detNb) :=
  Chains.total h (Chains.necessary h (Exchange.Proofs.here (Exchange.Proofs.chain_across h rfl)))
    (Fx.le_refl _) (Fx.one_le _)

theorem supp_push (γ : (model N).env Γ) (x : N) :
    supp (𝔸 := N) ((γ, x) : (model N).env (X :: Γ)) = insert x (supp γ) := by
  rw [supp_cons (I := model N) (A := X) γ x, supp_name, Finset.union_singleton]

end SSA.TypedCompleteness.ChainEquations.Proofs
