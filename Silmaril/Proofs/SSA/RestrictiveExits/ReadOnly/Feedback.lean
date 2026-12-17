module

public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Simulation

/-! From actual rounds to greatest and least fixed points. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
open RestrictiveExits.Proofs.Allocation
local notation "M" => Model.Mt (model N)
variable {X Y : Type} [Nominal N X] [Nominal N Y] {b : Bool}

def feedback (b : Bool) (t : X → Pre N (Y ⊕ X)) (x : X) : Pre N Y := fun Q =>
  (if b then Terminating.least else greatest) (fun R y => t y (Sum.elim Q R)) x

variable {j : Rel N X} {i : Rel N Y} {c : X → (model N).T (Y ⊕ X)}
  {A : Finset N} {w : World N} {x y : X} {p t : X → Pre N (Y ⊕ X)}

theorem Pull.feedback (hc : FunSupports (↑A : Set N) c) (a : j w x y)
    (body : ∀ u x y, w ≤ u → j u x y →
      Pull b (fun s => World.either (i s) (j s)) u (c x) (p y) (t y)) :
    Pull b i w (Tree.dagger c x) (feedback false p y) (feedback b t y) := by
  intro h g cells ready F Q R m
  rintro ⟨K, keep, start⟩
  -- The selected greatest-fixed-point invariant and a concrete run
  -- from the current visit that suffices for the requested posts.
  let Visit (x : X) (h : Heap N) (y : X) (g : Owned T) :=
    ∃ u, w ≤ u ∧ j u x y ∧ u.Cells h g.1.1 ∧ Ready b (Tree.dagger c x) h ∧
      matched i u F (Tree.dagger c x) h Q ≤ R ∧ g ∈ K y
  have here : Visit x h y g := ⟨w, w.refl, a, cells, ready, m, start⟩
  have one {x h y g} (r : Visit x h y g) (U : Family T X)
      (k : ∀ B x' h' y' g', (M).Exits (c x) h B (.inr x') h' → Disjoint B A →
        Visit x' h' y' g' → g' ∈ U y') : g ∈ t y (Sum.elim R U) := by
    obtain ⟨u, e, l, cells, r, m, key⟩ := r
    rw [Tree.dagger_fix] at r m
    refine body u x y e l cells (r.left hc.resume) (A ∪ F) _ _ ?_ (keep y key)
    rintro (z|z) g' ⟨hq, v, B, (x'|x'), h', n, rel, loc, ex, dis⟩
    · obtain ⟨ha, hf⟩ := Finset.disjoint_union_right.mp dis
      have end_ := ex.bind hc.resume ha (.ret x' h')
      rw [Finset.union_empty] at end_
      exact m z ⟨hq, v, B, x', h', n, rel, loc, end_, hf⟩
    · exact rel.elim
    · exact rel.elim
    · obtain ⟨ha, hf⟩ := Finset.disjoint_union_right.mp dis
      refine k B x' h' z g' ex ha ⟨v, World.trans e n, rel, loc, r.right hc.resume ex ha, ?_, hq⟩
      rintro t g'' ⟨hi, v', C, x'', h'', nv, hv, loc', ex', dis'⟩
      exact m t ⟨hi, v', B ∪ C, x'', h'', World.trans n nv, hv, loc', ex.bind hc.resume ha ex',
        Finset.disjoint_union_left.mpr ⟨hf, dis'⟩⟩
  cases b
  · let U := fun y => {g | ∃ x h, Visit x h y g}
    refine ⟨U, ?_, x, h, here⟩
    rintro z v ⟨a, h', r⟩
    exact one r U fun _ x' h'' _ _ _ _ k => ⟨x', h'', k⟩
  · intro U closed
    by_contra bad
    -- If a visit misses a pre-fixed point, some recursive successor
    -- must miss it too. That gives concrete divergence of the dagger.
    have div : (M).LoopDiverges c A x h := by
      refine ⟨fun x h => ∃ y g, Visit x h y g ∧ g ∉ U y, ⟨y, g, here, bad⟩, ?_⟩
      rintro a h' ⟨z, v, r, bad⟩
      right
      by_contra none
      refine bad (closed z (one r U ?_))
      intro B x' h'' y' g' ex dis next
      by_contra no
      exact none ⟨B, x', h'', ex, dis, y', g', next, no⟩
    exact ready.2 rfl (div.diverges (Model.mt_equivariant equivariant) hc (Finset.Subset.refl _))

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
