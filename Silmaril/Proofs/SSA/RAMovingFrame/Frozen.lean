module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Frames

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {c d : Tree (raSig A V).R X} {h h' g w w' : WStore A V} {D B N : Finset A} {x : X}

private abbrev frozen (A V : Type) [DecidableEq A] [Infinite A] [Nominal A V]
    (frame : WStore A V → WStore A V) : Env A (WStore A V) where
  Q := WStore A V
  frame := frame
  move _ _ _ _ := False

variable {f : WStore A V → WStore A V}

private theorem freezeExit (e : (raW A V).ExitsD D c w B x w') :
    ∀ {h g}, ¬ (raW A V).Faults c h → Join h (f g) w →
      ∃ h', Join h' (f g) w' ∧ (raW A V).AExits (frozen A V f) D c h g B ∅ x h' g := by
  induction e with
  | ret => exact fun _ j => ⟨_, j, .ret ..⟩
  | step st dis _ ih =>
    intro h g safe j
    obtain ⟨k, jk, _, sk⟩ := raW_persInv.frame ⟨acts_true _, safe⟩ j st
    obtain ⟨l, jl, el⟩ := ih sk jk
    exact ⟨l, jl, .step j st jk dis el⟩

private theorem thawExit {g g' : (frozen A V f).Q}
    (e : (raW A V).AExits (frozen A V f) D c h g B N x h' g') :
    ∀ {w w'}, Join h (f g) w → Join h' (f g') w' → (raW A V).Exits c w B x w' := by
  induction e with
  | ret => intro _ _ j k; rw [join_func j k]; exact .ret ..
  | move m => exact m.elim
  | step j st k _ _ ih =>
    intro _ _ j₀ j₁
    rw [join_func j₀ j]
    exact .step st (ih k j₁)

private theorem freezeDiv (e : (raW A V).DivD D c w)
    (safe : ¬ (raW A V).Faults c h) (j : Join h (f g) w) :
    (raW A V).ADiv (frozen A V f) D c h g := by
  refine ADiv.coind (fun D c h g => ∃ w, Join h (f g) w ∧ ¬ (raW A V).Faults c h ∧
    (raW A V).DivD D c w) ⟨w, j, safe, e⟩ ?_
  rintro _ _ _ _ ⟨w, jw, sw, dv⟩
  rcases dv.unfold with bot | ⟨B, c', w', st, dis, dv'⟩
  · exact .inl bot
  obtain ⟨k, jk, _, sk⟩ := raW_persInv.frame ⟨acts_true _, sw⟩ jw st
  exact .inr ⟨w, B, c', w', k, jw, st, jk, dis, w', jk, sk, dv'⟩

private theorem thawDiv (e : (raW A V).ADiv (frozen A V f) D c h g) (j : Join h (f g) w) :
    (raW A V).Diverges c w := by
  refine ⟨fun c w => ∃ D h, Join h (f g) w ∧ (raW A V).ADiv (frozen A V f) D c h g,
    ⟨D, h, j, e⟩, ?_⟩
  rintro _ _ ⟨_, _, jw, dv⟩
  rcases dv.unfold with bot | ⟨_, B, c', w', h', jk, st, jl, _, dv'⟩
  · exact .inl bot
  rw [join_func jw jk]
  exact .inr ⟨B, c', w', st, _, h', jl, dv'⟩

/-- Freeze any compatible frame and recover exact nominal outcomes and may-divergence. -/
theorem nominal_refines {s : Finset A} (hc : Supports (↑s : Set A) c)
    (hd : Supports (↑s : Set A) d) (safe : ¬ (raW A V).Faults c h)
    (ref : (raW A V).RefNom s c d h) : (raW A V).Refines c d {h} := by
  rintro h rfl g w j
  let D := s ∪ supp h ∪ supp g
  have ss : s ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have sh : supp h ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have sg : supp g ⊆ D := Finset.subset_union_right
  have named : (frozen A V id).Named D :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ m => m.elim, fun _ _ _ _ _ _ _ m => m.elim⟩
  have kg := (supp_supports g).mono (Finset.coe_subset.mpr sg)
  have fits : (frozen A V id).Fits h g := ⟨w, j⟩
  right
  refine ⟨raW_persInv.not_faults ⟨acts_true _, safe⟩ j, ?_, ?_⟩
  · rintro _ ⟨_, _, _, run, rfl⟩
    obtain ⟨B, x, w', e, eq⟩ := run.exitsD raW_equivariant D
    obtain ⟨h', j', a⟩ := freezeExit (f := id) e safe j
    have matchExit := ref.exits _ D g ss named kg fits ∅ g _ ⟨B, x, h', a, rfl⟩
    have kd : AKnown (frozen A V id) D d h g := ⟨named, hd.mono (Finset.coe_subset.mpr ss), sh, kg⟩
    obtain ⟨B', b, same, _⟩ := matchExit.exact raW_equivariant kd a.disjoint ∅
    refine ⟨B', x, w', thawExit b j j', eq.trans (Res.mk_congr ?_)⟩
    intro z hz
    rw [supp_prod, WStore.w1 _ _ _ j', ← Finset.union_assoc, ← supp_prod] at hz
    rcases Finset.mem_union.mp hz with hx | hg
    · exact (same z hx).symm
    · exact iff_of_false (fun hz => Finset.disjoint_left.mp e.disjoint hz (sg hg))
        (fun hz => Finset.disjoint_left.mp b.disjoint hz (Finset.mem_union_left _ (sg hg)))
  · intro dv
    have a := freezeDiv (f := id) (dv.divD raW_equivariant raW_noInvent hc D) safe j
    have b := ref.divAt _ D g ss named kg fits g a.divAt
    exact thawDiv (ADivAt.of_still (E := frozen A V id) b).1 j

open Silmaril.SSA.RAMovingFrame

/-- A named comparison implies ordinary nominal log refinement in each
permitted fixed frame. Only the implementation needs safety and support. -/
theorem named_fixed {s : Finset A} {F : WStore A V → Prop}
    (hc : Tree.FinSupp A c) (safe : ¬ (raW A V).Faults c h) (ref : NamedReplay F s c d h)
    (ok : F g) (j : Join h g w) : LogRefAt true c d w := by
  let E := frozen A V (fun _ => g)
  let D := s ∪ supp h ∪ supp g
  have ss : s ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have sh : supp h ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have kg : Supports (↑D : Set A) g :=
    (supp_supports g).mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have named : E.Named D :=
    ⟨fun π fix _ => (kg π fix).symm, fun _ _ _ _ _ _ m => m.elim, fun _ _ _ _ _ _ _ m => m.elim⟩
  have r := ref E (fun _ => ok) D g ss sh named kg ⟨w, j⟩
  right
  refine ⟨raW_persInv.not_faults ⟨acts_true _, safe⟩ j, ?_, ?_⟩
  · rintro _ ⟨_, _, _, run, rfl⟩
    obtain ⟨B, x, w', e, eq⟩ := run.exitsD raW_equivariant D
    obtain ⟨h', j', a⟩ := freezeExit (f := fun _ => g) (g := g) e safe j
    obtain ⟨C, k, ex, tr, vis⟩ := r.exits a
    obtain ⟨u, ju, tu⟩ := tracks_join tr (vis g) j'
    exact ⟨_, ⟨B, x, u, thawExit ex j ju, rfl⟩, B, x, w', u, eq, rfl, C, by simp, tu⟩
  · intro dv
    obtain ⟨_, hc⟩ := hc
    have a := freezeDiv (f := fun _ => g) (g := g) (dv.divD raW_equivariant raW_noInvent hc D) safe j
    exact thawDiv (ADivAt.of_still (E := E) (r.divAt a.divAt)).1 j

end Silmaril.Proofs.SSA.RAMovingFrame
