module

public import Silmaril.SSA.AllocationFreshness.Invariant.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

open HeapTypicality (effects)

variable {P : Assn (model N) Γ} {U : Assn (model N) (.base .loc :: Γ)} {φ : Fx}

private abbrev zero : Tm sig .pure Γ (.base .val) := .pop (S := sig) (.num 0) .unit

private theorem val_zero (γ : (model N).env Γ) : (model N).val zero γ = .num 0 := by
  simp only [zero, Model.val]
  rfl

/-- Extract the precise exception bound for the direct program. -/
theorem Proofs.direct_uniform (h : Bounded (.arr _ U φ) (realize (model N) direct) P) :
    Uniform P U := by
  obtain ⟨k, hk⟩ := h zero (.app .stoup (.var .z)) rfl (fun _ x => x) (by
    intro γ x
    simp only [RTm.den, Model.val, Model.var])
  refine ⟨k, fun γ w hw => ?_⟩
  obtain ⟨D, hd, he⟩ := hk γ w hw
  rw [val_zero] at he
  exact ⟨D, hd, he⟩

/-- Record the exception set by a ghost whose support contains it.
No ordering of the names is part of the predicate. -/
private noncomputable def protect (B : sig.Ty) (P : Assn (model N) Γ)
    (U : Assn (model N) (.base .loc :: Γ)) : Assn (model N) (B :: Γ) where
  sat δ := {w | w ∈ P.sat δ.1 ∧ ∀ x : N, x ∉ w.dom → x ∉ supp δ.2 → w.set x (.num 0) ∈ U.sat (δ.1, x)}
  smul_mem π δ w h := by
    refine ⟨P.smul_mem π _ _ h.1, fun x hd he => ?_⟩
    rw [Heap.smul_dom, FinPerm.mem_map] at hd
    change x ∉ supp (π • δ.2) at he
    rw [supp_smul, FinPerm.mem_map] at he
    have hh := U.smul_mem π _ _ (h.2 (π⁻¹ x) hd he)
    change π • (w.set (π⁻¹ x) (.num 0)) ∈ U.sat (π • δ.1, π (π⁻¹ x)) at hh
    rw [Heap.smul_set, Val.smul_num] at hh
    simpa using hh

private theorem covered (h : Uniform P U) :
    ∃ B : sig.Ty, P.Entails (protect B P U).ex := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨B, hb⟩ := covering_type (N := N) k
  refine ⟨B, fun γ w hw => ?_⟩
  obtain ⟨D, hd, he⟩ := hk γ w hw
  obtain ⟨b, hb⟩ := hb D hd
  exact ⟨b, hw, fun x hx hh => he x hx (fun h => hh (hb h))⟩

/-- The bound suffices for an original total, deterministic,
nonblocking typing. The proof names only the exceptions. -/
theorem Proofs.typed (h : Uniform P U) :
    Der (specs N) (effects N) (.reg .tot (.arr _ U .one)
      (realize (model N) direct) P Fx.detNb) := by
  obtain ⟨B, hp⟩ := covered h
  let F := protect B P U
  refine .conseq (.exReg (A := B) ?_) hp
  refine Der.subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.one) ?_ ?_
  swap
  · exact Fx.le_both (Fx.le_refl Fx.detNb) (Fx.one_le Fx.detNb)
  refine .conseq (.opFresh (𝓔 := effects N) (f := SEOp.alloc) (F := F)
    (ε := Fx.one) zero .unit rfl ?_) (fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩)
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨⟨γ, b⟩, x⟩ w ⟨⟨u, g, hu, hg, hj⟩, hf⟩
  change u = Heap.single x ((model N).val (Γ := B :: Γ) zero (γ, b)) at hu
  rw [val_zero] at hu
  subst u
  have hd := Heap.not_mem_right hj (show x ∈ (Heap.single x (.num 0)).dom by simp)
  have eq := join_func hj (join_comm (Heap.join_single hd (.num 0)))
  change Disjoint (supp (𝔸 := N) (x : N)) (supp ((γ, b) : (model N).env (B :: Γ))) at hf
  rw [supp_name, supp_cons, Finset.disjoint_singleton_left, Finset.mem_union, not_or] at hf
  change w ∈ U.sat (γ, (model N).val (Γ := .base .loc :: B :: Γ) (.var .z) ((γ, b), x))
  simp only [Model.val, Model.var, eq]
  exact hg.2 x hd hf.2

/-- Exact criterion for the equation between the program and its
routed form, using only the original typing and equation rules. -/
theorem Proofs.derivable_iff :
    Der (specs N) (effects N) (.eqReg (.arr _ U φ)
      (realize (model N) direct) (realize (model N) indirect) P) ↔ Uniform P U := by
  refine ⟨fun h => Proofs.direct_uniform (original h).1, fun h => ?_⟩
  refine .effEq (L := .arr _ U .one) ?_ rfl
  have ht := (Proofs.typed h).forgetReg
  have eta : Der (specs N) (effects N) (.lab .part (.arr _ U .one)
      (.lam (.app .stoup (.var .z))) (.arr _ U .one)) := by
    refine .lam (𝓔 := effects N) (ε := Fx.one) (.conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_)
    rintro ⟨γ, x⟩ w hw
    change w ∈ U.sat (γ, (model N).val (.var .z) (γ, x))
    simpa only [Model.val, Model.var] using hw
  have he := Der.congSletReg (Der.arrEta (t := .stoup) eta .stoup) ht.reflReg
  exact (he.transReg (Der.stoupBetaReg (Der.sletReg .stoup ht) ht)).symmReg

end SSA.AllocationFreshness
