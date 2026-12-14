module

public import Silmaril.Semantics.BrookesRA.Polling.Defs

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Polling.Proofs

open Classical Publication
attribute [local instance] byte_countable
variable {M : Model}

private theorem wf : WellFormed (finish 1) :=
  release_wellFormed (initial_wellFormed initial) (initial_down initial) (permitted 1)

private theorem before : down zero (finish 1) := down_insert (initial_down initial)

private theorem after : down one (finish 1) := release_down (initial_down initial) (permitted 1)

theorem next : Release one (finish 1) updated := by
  refine ⟨by unfold Message.valid; decide +kernel, by decide +kernel, ?_, ?_⟩
  · funext l
    cases l
    simp [updated, Message.time]
  · intro n hn
    simp only [finish, start, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> right <;> right <;> decide +kernel

/-- Any finite number of stale polls can precede the acquire. -/
theorem poll_hits (m : M.hasConcrete) (n : Nat) :
    Hits (While.approx (fun _ : Unit => While.guard (M := M) waiting) ret (n + 1) ())
      zero (finish 1) one (finish 1) () := by
  have check (b : View Unit) (hb : down b (finish 1)) (v : UInt8)
      (h : Hits (load (M := M) ()) zero (finish 1) b (finish 1) v) :
      Hits (While.guard (M := M) waiting) zero (finish 1) b (finish 1) (v == 0) := by
    refine bind_hits m h ?_
    exact bind_hits m (ret_hits wf hb 0) (ret_hits wf hb (v == 0))
  induction n with
  | zero =>
    have h := readonly_hits (n := release 1) m wf before
      (by simp [finish]) (permitted 1).later.le (fun _ => none) rfl
    have eq : join zero (release 1).view = one := funext fun _ => max_eq_right (permitted 1).later.le
    rw [eq] at h
    refine bind_hits m (check one after 1 h) ?_
    exact ret_hits wf after ()
  | succ n ih =>
    have h := readonly_hits (n := init) m wf before (by simp [finish, start]) le_rfl
      (fun _ => none) rfl
    have eq : join zero init.view = zero := funext fun _ => max_self _
    rw [eq] at h
    refine bind_hits m (check zero before 0 h) ?_
    exact bind_hits m (ret_hits wf before ()) ih

theorem cas_hits (m : M.hasConcrete) :
    Hits (cas (M := M) () 1 2) one (finish 1) two finalMem 1 := by
  have eq : join one (release 1).view = one := funext fun _ => max_self _
  refine rmw_hits (n := release 1) (e := updated) m wf after (by simp [finish])
    le_rfl _ ?_ rfl rfl (eq.symm ▸ next)
  simp [release, updated]

theorem test_hits (m : M.hasConcrete) :
    Hits (While.program (extra M) test) zero start two finalMem () := by
  have w := initial_wellFormed initial
  have h := initial_down initial
  have done := ret_hits (M := M) (release_wellFormed wf after next) (release_down after next) ()
  have left : Hits (While.program (extra M) Polling.writer) zero start one (finish 1) () := by
    refine bind_hits m (ret_hits w h 1) ?_
    exact store_hits w h (permitted 1)
  have right : Hits (While.program (extra M) Polling.reader) zero (finish 1) two finalMem () := by
    have poll : Hits (While.loop (fun _ : Unit => While.guard (M := M) waiting) ret ())
        zero (finish 1) one (finish 1) () := ⟨2, poll_hits m 1⟩
    refine bind_hits m poll ?_
    exact bind_hits m (cas_hits m) done
  refine bind_hits m (parallel_hits m left right (release_grows next)) ?_
  exact done

/-- The successful CAS returns 1 and writes 2. A fresh post-join load can return 2. -/
theorem observed_two (m : M.hasConcrete) :
    While.readsAfter (extra M) test () zero start 2 := by
  refine ⟨finalMem, join two two, bind_hits m (test_hits m) ?_⟩
  exact readonly_hits (n := updated) m (release_wellFormed wf after next)
    (release_down after next) (Finset.mem_insert_self ..) le_rfl (fun _ => none) rfl

end Silmaril.Semantics.BrookesRA.Polling.Proofs
