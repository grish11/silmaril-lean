module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Along
import Silmaril.Proofs.SSA.RAMovingFrame.Order
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Interrupted
import Silmaril.Proofs.SSA.RAMovingFrame.Nominal

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {F : WStore A V → Prop} {h k l : WStore A V} {c d : Tree (raSig A V).R X}
  {E : Env A (WStore A V)} {D B N s : Finset A} {q q' : E.Q} {C : Clock A}

theorem frame_tracks (vis : ∀ q, Visible C (E.frame q).val)
    (rel : Tracks C h.val k.val) (safe : ¬ (raW A V).Faults c h) :
    FrameReplay E D q c h c k := by
  refine ⟨?_, tracks_covers vis rel safe, tracks_divAt vis rel safe, tracks_infs vis rel safe⟩
  intro B N z l q' ex
  obtain ⟨m, e, p⟩ := tracks_along_exit vis rel safe ex
  exact ⟨C, m, e, p, vis⟩

theorem frame_trans {t : Tree (raSig A V).R X} (a : FrameReplay E D q c h d k)
    (b : FrameReplay E D q d k t l) : FrameReplay E D q c h t l := by
  refine ⟨?_, fun r => b.covers (a.covers r), fun r => b.divAt (a.divAt r),
    fun r => b.infs (a.infs r)⟩
  intro B N z m q' r
  obtain ⟨C, _, t, p, v⟩ := a.exits r
  obtain ⟨G, _, u, p', v'⟩ := b.exits t
  exact ⟨compose C G, _, u, tracks_trans p p', fun q => visible_comp (v q) (v' q)⟩

/-- Each concrete replay specializes to a replay in a named environment. -/
theorem named_of_along (a : ∀ E : Env A (WStore A V), (∀ q, F (E.frame q)) → AlongReplay E c h d h) :
    NamedReplay F s c d h := by
  intro E _ frames D q _ _ _ _ _
  have p := a E frames
  exact ⟨p.exits, p.covers, p.divAt, p.infs⟩

/-- Syntactic overwrite elimination supplies the body comparison even when
the unchanged continuation allocates or the writes repeat forever. -/
theorem named_overwrites {τ x : A} (p : Overwrites τ x c d) (cur : AtLast h.val τ x)
    (safe : ¬ (raW A V).Faults c h) (old : ∀ g, F g → SeesOld x h.val g.val) :
    NamedReplay F s c d h := by
  exact named_of_along fun E frames => overwrites_along p cur safe (fun q => old _ (frames q))

omit [Infinite A] in
theorem grown (sD : s ⊆ D) : s ⊆ D ∪ B ∪ N :=
  sD.trans (Finset.subset_union_left.trans Finset.subset_union_left)

theorem bindCovers {g : X → Tree (raSig A V).R Y}
    (hg : FunSupports (↑s : Set A) g) (sD : s ⊆ D) (r : (raW A V).ACovers E D c h q q') :
    (raW A V).ACovers E D (Tree.bind c g) h q q' := by
  obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp r
  exact (r.bind_left hg sD).covers

theorem bindDivAt {g : X → Tree (raSig A V).R Y}
    (hg : FunSupports (↑s : Set A) g) (sD : s ⊆ D) (r : (raW A V).ADivAt E D c h q q') :
    (raW A V).ADivAt E D (Tree.bind c g) h q q' := by
  obtain ⟨_, _, _, _, r, dv⟩ := aDivAt_iff.mp r
  exact (r.bind_left hg sD).divAt (dv.bind_left hg (grown sD))

end Silmaril.Proofs.SSA.RAMovingFrame
