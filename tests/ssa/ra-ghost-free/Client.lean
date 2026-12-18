module

import Silmaril.SSA.RAGhostFree.Thms
import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms

/-!
# A ghost observation, its actual RA exit and two invalid triple rules

Independent client of Neel Krishnaswami's *ssa-v2*.
See the [guide](../../../docs/ssa/ssa-v2/comparisons/ra-ghost-free.md).
-/

namespace SSA.RAGhostFree.Client

open Designated Designated.Ref Designated.SC
open Designated.SC.Std (model thr specs ax)
open V029ee33c.Ref (CRule CDer CDerOn)
open Vff77e904.SC.Std (eff)
open Nom SepAlg RAV
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev A : Std.sigD16.Ty := .unit
private abbrev allRules (_ : Bool) (_ : CRule) := True
private abbrev D := CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) allRules
private abbrev obs (Γ : Ctx Std.sigD16) := Designated.Ref.obsA T Γ ⊤ ∅
private abbrev Q : CAssn T [A] := .emp
private abbrev L : LTyR T.parts [] (.arr A) := .arr A ((obs [A]).star Q) Fx.one
private abbrev ghost : Assn (model ℕ).toInterpretation [A] := .emp
private abbrev ret : CTm T [] .nil (.arr A) .reg := .app .stoup .unit
private abbrev program : CTm T [] .nil (.arr A) .reg := .observe A ghost (.app .stoup .unit)
private abbrev grade := Fx.both Fx.one Fx.one

-- Observe the empty heap at unit, keep the full obligation and return unit.
private theorem typed : D (.reg .tot L program (obs []) grade) := by
  have e : (liftA T (ghost.subst .unit)).star (obs []) = obs [] := by
    change (liftA T .emp).star (obs []) = obs []
    rw [Designated.Ref.liftA_emp, Designated.Ref.emp_star]
  rw [← e]
  refine V029ee33c.Ref.CDerOn.observe (𝓔 := eff ℕ) (rules := allRules) trivial .tot (ε := Fx.one) .unit ?_ ?_ ?_
  · intro γ _ w w₁ p₁ w₂ p₂ x y _ _ _ _
    exact Subsingleton.elim (α := PUnit) x y
  · exact fun _ _ => trivial
  · rw [e]
    unfold L Q
    rw [Designated.Ref.star_emp]
    exact CDerOn.exit (fun _ _ => trivial) .tot .unit (Fx.le_refl _) (fun _ _ h => h.1)

-- Use the outer equation-effect rule to recover the original grade.
-- This tests availability of the rule without claiming it is indispensable.
private theorem recovered : D (.reg .tot L program (obs []) grade) :=
  (CDer.eqEffectReg .tot (.subEffectReg .tot typed.toCDer (Fx.le_none _))
    (.reflReg (b := true) (.forgetReg typed.toCDer)) (.forgetReg typed.toCDer)).toOn

private theorem guarded_out : ¬ (∀ b, ¬ allRules b .eqEffectReg) ∧
    ¬ (∀ b, ¬ allRules b .eqEffectLab) ∧ allRules false .roInvTot ∧ allRules true .fixUnif :=
  ⟨fun h => h true trivial, fun h => h false trivial, trivial, trivial⟩

private abbrev R := over ℕ
private abbrev heaps : Set (Heap ℕ) := {emp}
private abbrev V := R.vlift emp
private abbrev frame := R.lift (Heap.single 2 (.num 13))

private theorem admitted : heaps ⊆ entries (obs []) := by
  rintro _ rfl
  exact ⟨rfl, rfl⟩

private theorem current : (V, emp) ∈ R.upPre heaps :=
  ⟨R.erase_emp, R.cur_emp _⟩

-- Historical controls on the bare return at a compatible rule selection.
private abbrev segment (_ : Bool) (c : CRule) := c.NoEqEffectA1

private theorem bare (μ : Mode) :
    CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) segment (.reg μ L ret (obs []) Fx.one) := by
  unfold L Q
  rw [Designated.Ref.star_emp]
  exact CDerOn.exit (fun _ h => h.1.1) μ .unit (Fx.le_refl _) (fun _ _ h => h)

private theorem old_total : RPoolTripleTotalV (mach ℕ) (target ret) (R.upPre heaps)
    (plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  V029ee33c.RAV.run_tripleTotal_er_mach_std (Vff77e904.SC.Std.eff_actValid ℕ)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl) (fun _ h => h.1.2 rfl)
    (bare .tot) admitted

private theorem old_part : RPoolTripleV (mach ℕ) (target ret) (R.upPre heaps)
    (plusR (R.upQ (fun _ => exitPost ((obs [A]).star Q) (Obs.obs ⊤ ∅)) ∅)) :=
  V029ee33c.RAV.run_triple_er_mach_std (Vff77e904.SC.Std.eff_actValid ℕ)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl) (fun _ h => h.1.2 rfl)
    (bare .part) admitted

-- Krishnaswami's alloc(7), read, free, return program. Adapt the
-- allocation prefix of SC/Std/EqExample and reuse his read/free typing.
open Designated.SC.Std (prog3 lty7 post7 alloc_preAt alloc_postAt_num)

private theorem read_grade : D (.reg .part lty7 prog3 (obs []) Fx.one) := by
  have h : D (.reg .part lty7 prog3 (obs [])
      (Fx.both Fx.detNb (Fx.both Fx.one (Fx.both Fx.detNb Fx.one)))) := by
    unfold prog3 obs
    refine CDerOn.conseq trivial .part (CDerOn.opL trivial .part (f := SSA.Std.SEOpD16.alloc)
      _ .unit (F := Designated.Ref.obsA T [] ⊤ ∅) ?_)
      (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
    dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
    rw [alloc_postAt_num, obsA_wk]
    exact V029ee33c.SC.Std.readFree_der.toCDer.toOn
  exact (CDer.eqEffectReg .part h.toCDer (V029ee33c.SC.Std.prog3_eq true).toCDer
    V029ee33c.SC.Std.exit7_der.toCDer).toOn

private theorem read_seven : RPoolTripleV (mach ℕ) (target prog3) (R.upPre heaps)
    (plusR (R.upQ (fun _ => exitPost ((obs [_]).star post7) (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple read_grade admitted

private theorem live_frame : frame ≠ emp := by
  intro bad
  have h := congrArg R.erase bad
  rw [show R.erase frame = Heap.single 2 (.num 13) from R.erase_lift _, R.erase_emp] at h
  have e := congrArg (fun w : Heap ℕ => w.val 2) h
  change some (Val.num 13 : Val ℕ) = none at e
  cases e

private theorem total : RPoolTripleTotalV (mach ℕ) (target program) (R.upPre heaps)
    (plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  run_tripleTotal recovered admitted

private theorem part : RPoolTripleV (mach ℕ) (target program) (R.upPre heaps)
    (plusR (R.upQ (fun _ => exitPost ((obs [A]).star Q) (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple (CDerOn.forgetReg trivial recovered) admitted

private theorem progress : ¬ RPoolFaults (mach ℕ) (target program, Views.init V) frame ∧
    ¬ RPoolDiverges (mach ℕ) (target program, Views.init V) frame ∧
    ¬ RPoolDeadlocks9BA (mach ℕ) (target program, Views.init V) frame :=
  ⟨(part V emp frame frame current (join_comm (join_emp frame))).1,
    total.2 V emp frame frame current (join_comm (join_emp frame))⟩

private theorem erasure : program.erased = ret.erased := rfl

private theorem actual_exit :
    RPoolExitsV (mach ℕ) (target program, Views.init V) frame ∅ PUnit.unit V frame := by
  apply RPoolExitsV.done
  exact ⟨Tree.fs_val (s := ∅) (fun π _ => Tree.smul_ret π PUnit.unit), fun _ _ h => by cases h⟩

private theorem source_exit :
    ∃ B x U w, RPoolExitsV (overT ℕ).MR (source program, Views.init V) frame B x U w ∧
      Res.mk B (x, U, w) = Res.mk (∅ : Finset ℕ) (PUnit.unit, V, frame) :=
  (exits_iff (CDerOn.forgetReg trivial recovered)
    ⟨admitted current.1, current.2⟩ (join_comm (join_emp frame)) _).2
    ⟨∅, PUnit.unit, V, frame, actual_exit, rfl⟩

-- An actual exit forces any claimed postcondition to be inhabited,
-- even though the triple may choose a different nominal representative.
private theorem inhabited_post {post : Set (PUnit × RA.View ℕ × Mem ℕ)}
    (h : RPoolTripleV (mach ℕ) (target program) (R.upPre heaps) post) : post.Nonempty := by
  obtain ⟨_, x, v, p, _, _, _, _, _, hm⟩ :=
    (h V emp frame frame current (join_comm (join_emp frame))).2 _ _ _ _ actual_exit ∅
  exact ⟨(x, v, p), hm⟩

-- The empty part really does satisfy emp, but carries no obligation.
-- It is the wrong initial part even at the empty heap.
private theorem missing_entry :
    D (.reg .part (.arr A Q Fx.one) ret .emp Fx.one) ∧
    ((Designated.Ref.Assn.emp : CAssn T []).sat PUnit.unit).Nonempty ∧
    ¬ heaps ⊆ entries (.emp : CAssn T []) ∧
    ¬ RPoolTripleV (mach ℕ) (target ret) (R.upPre heaps)
      (plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) := by
  refine ⟨CDerOn.exit (fun _ _ => trivial) .part .unit (Fx.le_refl _) (fun _ _ h => h),
    ⟨_, rfl⟩, ?_, ?_⟩
  · intro h
    have bad := h (show emp ∈ heaps from rfl)
    have e : Obs.obs ⊤ ∅ = Obs.none := congrArg Prod.snd bad
    cases e
  · intro h
    obtain ⟨_, _, _, ⟨⟨O, bad⟩, _⟩, _⟩ := inhabited_post h
    have e : Obs.obs ⊤ O = Obs.none := congrArg Prod.snd bad
    cases e

-- An admitted total typing may return the full observation itself.
-- Treating that whole assertion as the residual would demand it at Obs.none.
private theorem missing_return_split :
    D (.reg .tot (.arr A (obs [A]) Fx.one) program (obs []) grade) ∧
    ¬ RPoolTripleTotalV (mach ℕ) (target program) (R.upPre heaps)
      (plusR (R.upQ (fun _ => exitPostT (obs [A])) ∅)) := by
  refine ⟨?_, fun h => ?_⟩
  · simpa only [L, Q, Designated.Ref.star_emp] using recovered
  · obtain ⟨_, _, _, ⟨⟨_, bad⟩, _⟩, _⟩ := inhabited_post h.1
    cases bad

end
end SSA.RAGhostFree.Client
