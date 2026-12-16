module

public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Chains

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

variable {r s : R N Γ A} {γ : (model N).env Γ} {a : (model N).ty A} {u : Heap N}

theorem prod_perm (π : FinPerm N) (h : Produces r γ a u) : Produces r (π • γ) (π • a) (π • u) := by
  induction h with
  | ret v γ => rw [← (model N).val_smul, NomSepAlg.smul_emp]; exact .ret _ _
  | @alloc Γ v t γ x a q w hx _ hj ih =>
    refine .alloc v (x := π x) ?_ ih ?_
    · rw [supp_smul, FinPerm.mem_map]
      simpa using hx
    rw [(model N).val_smul, ← Heap.smul_single]
    exact NomSepAlg.join_smul π hj

theorem prod_ren (h : Produces r γ a u) (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    (eq : (model N).renEnv ρ δ = γ) (sup : supp (𝔸 := N) δ ⊆ supp γ) :
    Produces (r.ren ρ) δ a u := by
  induction h generalizing Δ with
  | ret v γ =>
    have d := Produces.ret (N := N) (v.ren ρ) δ
    rwa [Model.val_ren, eq] at d
  | @alloc Γ v t γ x a q w hx _ hj ih =>
    refine .alloc (v.ren ρ) (fun h => hx (sup h)) (ih ρ.lift (δ, x) ?_ ?_) ?_
    · rw [Model.renEnv_lift, eq]
    · rw [supp_push, supp_push]
      exact Finset.insert_subset_insert x sup
    rwa [Model.val_ren, eq]

theorem prod_swap {t : R N (X :: X :: Γ) A} {x y : N} (h : Produces t ((γ, y), x) a u) :
    Produces (t.ren Ren.swap) ((γ, x), y) a u := by
  refine prod_ren h Ren.swap _ (Model.renEnv_swap ..) ?_
  rw [supp_push (Γ := X :: Γ) (γ, x) y, supp_push (Γ := X :: Γ) (γ, y) x,
    supp_push γ x, supp_push γ y, Finset.insert_comm]

theorem move_fresh {x y : N} (hx : x ∉ supp γ) (hy : y ∉ supp γ) :
    FinPerm.swap x y • ((γ, x) : (model N).env (X :: Γ)) = (γ, y) := by
  have h : FinPerm.swap x y • γ = γ := smul_eq_of_fixes_supp fun z hz =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hz)) (fun e => hy (e ▸ hz))
  change (FinPerm.swap x y • γ, FinPerm.swap x y x) = (γ, y)
  rw [h, FinPerm.swap_apply_left]

theorem match_perm (π : FinPerm N) (h : Match r s γ) : Match r s (π • γ) := by
  obtain ⟨a, u, hr, hs⟩ := h
  exact ⟨π • a, π • u, prod_perm π hr, prod_perm π hs⟩

end SSA.TypedCompleteness.ChainEquations.Proofs
