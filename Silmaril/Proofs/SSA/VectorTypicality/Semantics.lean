module

public import Silmaril.SSA.VectorTypicality.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

open Machine

private theorem terminal {Q : Post N Γ A} (hq : Q.Functional) (γ : (model N).env Γ)
    (g : Heap N) :
    (model N).M.OutIs ((generate 0 Q).den γ) g (Q.outcomes γ [] g) := by
  have eq : (generate 0 Q).den γ = (model N).inhale A (Q.last.fam γ) := by
    change Tree.bind _ (fun x => Tree.ret ((model N).val (.var .z) (γ, x))) = _
    simp only [Model.val, Model.var, Tree.bind_ret]
  rw [eq]
  have ho : (model N).M.OutIs ((model N).inhale A (Q.last.fam γ)) g
      (inhaleSet (Q.last.fam γ) g) := outIs_op rfl
  have empty : ∀ a u, u ∈ Q.sat γ [] a → supp (𝔸 := N) (a, u) \ supp (Q.last.fam γ) = ∅ := by
    intro a u hu
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    refine supp_subset fun π hf => ?_
    have h : π • u ∈ (π • Q.last.fam γ).sat (π • a) := Fam.mem_smul_sat.mpr hu
    rw [smul_eq_of_fixes_supp hf] at h
    exact hq _ _ _ _ _ _ h hu
  refine ⟨ho.1, ho.2.1, fun o => (ho.2.2 o).trans ?_⟩
  constructor
  · rintro ⟨a, u, w, hu, hj, _, eq⟩
    rw [empty a u hu] at eq
    exact ⟨a, u, w, hu, join_comm hj, eq⟩
  · rintro ⟨a, u, w, hu, hj, eq⟩
    refine ⟨a, u, w, hu, join_comm hj, ?_, ?_⟩
    · rw [empty a u hu]; simp
    · rw [empty a u hu]; exact eq

/-- The nominal exits may be computed at *any* vector fresh for
the environment and frame. The set can be empty. -/
theorem Proofs.generate_out {Q : Post N Γ A} (hq : Q.Functional)
    {γ : (model N).env Γ} {g : Heap N} {n : ℕ} {ys : List N}
    (hy : Fresh n ys (supp γ ∪ supp g)) :
    (model N).M.OutIs ((generate n Q).den γ) g (Q.outcomes γ ys g) := by
  induction n generalizing Γ ys with
  | zero =>
    have hz := List.length_eq_zero_iff.mp hy.1
    subst ys
    exact terminal hq γ g
  | succ n ih =>
    cases ys with
    | nil => simp [Fresh] at hy
    | cons y ys =>
      obtain ⟨hf, ht⟩ := (fresh_cons n y ys _).mp hy
      rw [Finset.mem_union, not_or] at hf
      let δ : (model N).env (.base .loc :: Γ) := (γ, y)
      have e : supp (𝔸 := N) δ ∪ supp g = insert y (supp γ ∪ supp g) := by
        change supp (γ, y) ∪ supp g = _
        rw [supp_prod, supp_name]
        ext i; simp
      have hnext : Q.next.Functional := fun _ _ _ _ _ _ h h' => hq _ _ _ _ _ _ h h'
      have ho := ih hnext (γ := δ) (e.symm ▸ ht)
      have hM := withGhost_equivariant (El := TyDen (base N)) (equivariant (𝔸 := N))
      have hI := withGhost_noInvent (El := TyDen (base N)) (noInvent (𝔸 := N)) Heap.w1
      have hs : Supports (↑(∅ : Finset N) : Set N) ((model N).new : (model N).T N) :=
        fun π _ => (model N).smul_new π
      have hd := funSupports_cont (generate n Q.next) γ (model N).ofName (model N).ofName_smul
      have hnew : (model N).M.OutIs (model N).new g (newSet g) := outIs_op rfl
      rw [newSet_eq hf.2] at hnew
      obtain ⟨hnf, hex, hnd⟩ := bind_uniq hM hI hs hd hnew.1 hnew.2.1
        ((hnew.2.2 _).mpr rfl) (fun o h => (hnew.2.2 o).mp h)
        (Finset.disjoint_singleton_left.mpr hf.1)
      refine ⟨mt hnf.mp ho.1, mt hnd.mp ho.2.1, fun o => (hex o).trans ?_⟩
      constructor
      · rintro ⟨o', he, rfl⟩
        obtain ⟨a, u, w, hu, hj, rfl⟩ := (ho.2.2 _).mp he
        exact ⟨a, u, w, hu, hj, by rw [Res.nu_mk, List.toFinset_cons, Finset.singleton_union]⟩
      · rintro ⟨a, u, w, hu, hj, rfl⟩
        exact ⟨_, (ho.2.2 _).mpr ⟨a, u, w, hu, hj, rfl⟩, by
          rw [Res.nu_mk, List.toFinset_cons, Finset.singleton_union]⟩

theorem Proofs.determinate {P : Assn (model N) Γ} (hp : Exact P) (γ : (model N).env Γ) :
    (P.wk (A := .unit)).fam γ |>.Determinate := by
  intro _ _ _ _ _ _ _ hj hk h k
  obtain rfl := hp γ h k
  exact ⟨rfl, join_cancel hj hk⟩

/-- Exhale removes exactly the owned part, before generating names.
No extra freshness relative to the consumed heap is required. -/
theorem Proofs.spec_out {P : Assn (model N) Γ} {Q : Post N Γ A} (hp : Exact P)
    (hq : Q.Functional) {γ : (model N).env Γ} {p g w : Heap N} (hh : p ∈ P.sat γ)
    (j : Join p g w) {n : ℕ} {ys : List N} (hy : Fresh n ys (supp γ ∪ supp g)) :
    (model N).M.OutIs ((spec n P Q).den γ) w (Q.outcomes γ ys g) := by
  let δ : (model N).env (.unit :: Γ) := (γ, PUnit.unit)
  have e : supp (𝔸 := N) δ = supp γ := by
    rw [show supp (𝔸 := N) δ = _ from supp_cons γ (A := .unit) PUnit.unit]
    exact Finset.union_eq_left.mpr (supp_subset fun _ _ => rfl)
  have hskip : Q.skip.Functional := fun _ _ _ _ _ _ h h' => hq _ _ _ _ _ _ h h'
  have ho := Proofs.generate_out hskip (γ := δ) (g := g) (by rwa [e])
  refine ho.of_out_eq ?_
  let f := (P.wk (A := .unit)).fam γ
  exact out_op_bind_uniq (withGhost_equivariant equivariant) (withGhost_noInvent noInvent Heap.w1)
    (a := exhA (asig N) (.unit : sig.Ty) f) (x := PUnit.unit)
    (funSupports_cont (generate n Q.skip) γ id fun _ _ => rfl) (by
      show orFault (exhaleSet f w) = _
      rw [exhaleSet_eq (Proofs.determinate hp γ) (join_comm j) hh Heap.w1, orFault_singleton]
      rfl)

end SSA.VectorTypicality
