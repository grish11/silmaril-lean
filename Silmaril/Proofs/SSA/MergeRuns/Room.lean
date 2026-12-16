module

public import Silmaril.SSA.MergeRuns.Defs

/-!
# Sharp room conditions for finite lists

The sufficiency arguments use Neel Krishnaswami's `Cov` lemmas and adapt his
insertion proof in *ssa-v2*, `lean/SSA/Par/Merge.lean`. The intersection
condition and converses are Silmaril additions. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.MergeRuns.Proofs
open SepAlg

variable {W Q : Type*} [SepAlg W] {l m r : W} {pre tl : List W} {qs : List Q}

theorem drop_cov (f : Q → W) (le : room m ⊆ room l ∨ room m ⊆ room r)
    (cv : Cov (fun h q => f q ∈ room h) (pre ++ l :: m :: r :: tl) qs) :
    Cov (fun h q => f q ∈ room h) (pre ++ l :: r :: tl) qs := by
  refine Cov.congr ?_ pre qs cv
  intro _ c
  rcases le with hl | hr
  · exact c.drop_of_le_left (C := fun h q => f q ∈ room h) (fun _ hf => hl hf) rfl
  · exact c.drop_of_le_right (C := fun h q => f q ∈ room h) (fun _ hf => hr hf) rfl

omit [SepAlg W] in
private theorem insert_head {C : W → Q → Prop} (ge : ∀ q, C l q → C r q → C m q)
    {xs : List W} (cv : Cov C xs qs) : xs = l :: r :: tl → Cov C (l :: m :: r :: tl) qs := by
  induction cv with
  | one => intro e; cases e
  | step a b _ =>
    intro e
    obtain ⟨rfl, e₁⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₁
    exact .step a (.step (ge _ a b.head) b)
  | move a _ ih =>
    intro e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact .move a (ih rfl)

theorem insert_cov (f : Q → W) (ge : room l ∩ room r ⊆ room m)
    (cv : Cov (fun h q => f q ∈ room h) (pre ++ l :: r :: tl) qs) :
    Cov (fun h q => f q ∈ room h) (pre ++ l :: m :: r :: tl) qs := by
  refine Cov.congr ?_ pre qs cv
  intro _ c
  exact insert_head (C := fun h q => f q ∈ room h) (fun _ hl hr => ge ⟨hl, hr⟩) c rfl

/-- An ordered pair of test frames forces a shortcut to cross too soon or too late. -/
theorem drop_iff (l m r : W) :
    (∀ gs, Cov (fun h g => g ∈ room h) [l, m, r] gs → Cov (fun h g => g ∈ room h) [l, r] gs) ↔
      room m ⊆ room l ∨ room m ⊆ room r := by
  refine ⟨?_, fun le _ cv => drop_cov (pre := []) id le cv⟩
  intro H
  by_cases hl : room m ⊆ room l
  · exact Or.inl hl
  right
  obtain ⟨a, ha, na⟩ := Set.not_subset.mp hl
  intro b hb
  have e : ∀ h : W, emp ∈ room h := fun h => ⟨h, join_emp h⟩
  have cv : Cov (fun h g => g ∈ room h) [l, m, r] [emp, a, b, emp] :=
    .step (e l) (.move (e m) (.move ha (.move hb (.step (e m) (.one (e r))))))
  cases H _ cv with
  | move _ next => exact (na next.head).elim
  | step _ next =>
    cases next with
    | move _ next =>
      cases next with
      | move _ next => exact next.head

theorem insert_iff (l m r : W) :
    (∀ gs, Cov (fun h g => g ∈ room h) [l, r] gs → Cov (fun h g => g ∈ room h) [l, m, r] gs) ↔
      room l ∩ room r ⊆ room m := by
  refine ⟨?_, fun ge _ cv => insert_cov (pre := []) id ge cv⟩
  rintro H g ⟨hl, hr⟩
  cases H [g] (.step hl (.one hr)) with
  | step _ next => exact next.head

end SSA.MergeRuns.Proofs
