module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms
import Silmaril.Proofs.SSA.RAMovingFrame.Bind
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes

/-! Use Krishnaswami's sequential image on separately owned parts. -/

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {c d : Tree (raSig A V).R X} {t : Tree (raSig A V).R Y}
  {h k w : WStore A V} {D : Finset A} {shift : Bool}

private theorem serial (safe : ¬ (raW A V).Faults c h) (other : ¬ (raW A V).Faults t k)
    (j : Join h k w) (kn : Known D c t w) :
    (raW A V).out (raWSched.inter c t) w =
      (raW A V).out (c.bind fun x => t.bind fun y => Tree.ret (x, y)) w := by
  apply raWSched.out_inter_seq_left raW_equivariant raW_noInvent WStore.w1 raW_localInv raW_persInv
    _ ⟨acts_true c, safe⟩ ⟨acts_true t, other⟩ (join_emp k) j kn
  intro c h g w a κ O _ _ _ ok
  exact Set.nonempty_iff_ne_empty.mpr (fun e => raW_not_blocked a w (e ▸ ok))

/-- Interleave the same local thread with either program. Only the initial
whole store needs log refinement. Each thread is safe on its own part. -/
theorem logRefAt_inter (ref : LogRefAt shift c d w) (left : ¬ (raW A V).Faults c h)
    (right : ¬ (raW A V).Faults d h) (other : ¬ (raW A V).Faults t k)
    (j : Join h k w) (kn : Known D c t w) (kn' : Known D d t w) :
    LogRefAt shift (raWSched.inter c t) (raWSched.inter d t) w := by
  have a := (out_eq_iff_refAt.mp (serial left other j kn)).1
  have b := (out_eq_iff_refAt.mp (serial right other j kn')).2
  exact logRefAt_trans (refAt_log shift a)
    (logRefAt_trans (logRefAt_bind_left kn.s₁ (funSupports_seqImage' kn.s₂) ref) (refAt_log shift b))

/-- Match both results in the original two-thread pool up to the chosen
log order, and preserve may-divergence. There is no fault-top alternative. -/
theorem logRefAt_pool (ref : LogRefAt shift c d w) (left : ¬ (raW A V).Faults c h)
    (right : ¬ (raW A V).Faults d h) (other : ¬ (raW A V).Faults t k)
    (j : Join h k w) (kn : Known D c t w) (kn' : Known D d t w) :
    (∀ o, (raW A V).PExitsTo D c t w o → ∃ p, (raW A V).PExitsTo D d t w p ∧ LogOrder shift o p) ∧
      ((raW A V).PDiv D c t w → (raW A V).PDiv D d t w) := by
  have safe := raWSched.not_faults_inter raW_equivariant raW_noInvent kn' (fun _ _ _ hp =>
    hp.safe raW_persInv raW_persInv ⟨acts_true d, right⟩ ⟨acts_true t, other⟩ (join_emp k) j)
  obtain ⟨_, ex, div⟩ := (logRefAt_inter ref left right other j kn kn').resolve_left safe
  constructor
  · intro o u
    obtain ⟨p, e, tr⟩ := ex o ((raWSched.exitsTo_inter_iff raW_equivariant raW_noInvent kn o).mpr u)
    exact ⟨p, (raWSched.exitsTo_inter_iff raW_equivariant raW_noInvent kn' p).mp e, tr⟩
  · intro dv
    have d := div ((raWSched.divD_inter_iff raW_noInvent kn).mpr dv).diverges
    exact (raWSched.divD_inter_iff raW_noInvent kn').mp
      (d.divD raW_equivariant raW_noInvent (kn'.inter raWSched) D)

end Silmaril.Proofs.SSA.RAMovingFrame
