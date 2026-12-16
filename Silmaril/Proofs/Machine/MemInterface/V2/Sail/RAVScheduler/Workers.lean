module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Examples

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

theorem pair_matches {a b : SchedulerRA.Tree X} (ha : SSA.HasSupp a) (hb : SSA.HasSupp b) :
    Matches (((St.init a).addThr 3 b).setLock 2 .free)
      (((St.init (translate a)).addThr 3 (translate b)).setLock 2 .free) := by
  refine ⟨?_, rfl, ?_⟩
  · intro i
    rw [St.tree_setLock, St.tree_setLock]
    by_cases he : i = .inl 3
    · subst i
      rw [St.tree_addThr_self _ _ hb, St.tree_addThr_self _ _ (translate_supported hb)]; rfl
    · rw [St.tree_addThr_of_ne he, St.tree_addThr_of_ne he]
      cases i with
      | inl => rfl
      | inr =>
        change (St.init (translate a)).tree Thr.main = ((St.init a).tree Thr.main).map translate
        rw [St.tree_init_main ha, St.tree_init_main (translate_supported ha)]; rfl
  · intro j
    rw [St.mode_setLock, St.mode_setLock]
    by_cases he : j = 3
    · subst j; rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne he, St.mode_addThr_of_ne he]; rfl

theorem workers_aligned :
    Aligned 0 2 start (SchedulerRA.single 1 1) ravWorkers := by
  refine ⟨pair_matches loop_supported loop_supported, ?_, ?_⟩
  · rw [ravWorkers, SSA.RAV.erase_ofHeap]
    intro x
    change (SSA.Heap.single 1 (.num 1)).val x = _
    by_cases hit : x = 1 <;> simp [SSA.Heap.single_val, SchedulerRA.single, value, hit]
  · change SSA.RAV.Cur (ravWorkers.views.lock 2) ravWorkers.mem
    rw [ravWorkers, SSA.RAV.Views.lock_setLock_self]
    exact SSA.RAV.cur_ofHeap _

theorem workers_ready :
    Ready 0 2 points start := by
  refine ⟨workers_protected, by simp [start, workers, MixedScheduler.site, St.lk_setLock, Protocol.initial], ?_⟩
  intro i t ht
  have ok : i = Thr.main ∨ i = .inl 3 := by
    cases i with
    | inr => exact .inl rfl
    | inl j =>
      have mem := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, ht⟩)
      simp [start, MixedScheduler.site, workers, St.thr_setLock, St.thr_dom_addThr, St.thr_init, SSA.FMap.empty] at mem
      exact .inr (congrArg Sum.inl mem)
  have eq := Option.some.inj (ht.symm.trans (worker_trees i ok))
  exact ⟨by rcases ok with rfl | rfl <;> rfl, false, .inl ⟨rfl, eq⟩, by simp⟩

theorem points_closed :
    Closed 2 ravWorkers.mem.dom points := by
  intro h a f ok
  rcases ok with ⟨rfl, eq⟩ | ⟨rfl, eq | eq⟩
  · rw [loop_unfold] at eq
    cases SSA.Tree.node_act_inj eq
    cases SSA.Tree.node_inj eq
    exact ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩
  · unfold writing at eq
    cases SSA.Tree.node_act_inj eq
    cases SSA.Tree.node_inj eq
    exact ⟨rfl, Finset.mem_singleton_self _, ⟨1, rfl⟩, ⟨1, rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩
  · unfold releasing at eq
    cases SSA.Tree.node_act_inj eq
    cases SSA.Tree.node_inj eq
    exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem points_live (h : Bool) (t : SchedulerRA.Tree PUnit) (ok : points h t) :
    ¬ SSA.Ended t := by
  rcases ok with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
  all_goals first | rw [loop_unfold] | unfold writing | unfold releasing
  all_goals
    rintro (⟨_, eq⟩ | ⟨_, eq⟩)
    · exact SSA.Tree.ret_ne_node _ _ _ eq.symm
    · cases SSA.Tree.node_act_inj eq

/-- Every schedule of the two actual recursive workers, including starvation. -/
theorem workers_iff {q : Nat → RawState PUnit} {k : Nat → Tick} (first : q 0 = start)
    (b : RaceLadder.Model) :
    RawRuns b 0 q k (SchedulerRA.single 1 1) ↔
      ∃ m, m 0 = SchedulerRA.single 1 1 ∧ Lifted 0 2 ravWorkers q k m := by
  exact program_iff points_closed (first.symm ▸ workers_ready) (first.symm ▸ workers_aligned) points_live

/-- Alternation witnesses divergence even after the scheduler's fault override. -/
theorem workers_out :
    (∃ q, q 0 = start ∧ Lifted 0 2 ravWorkers q alternating (fun _ => SchedulerRA.single 1 1)) ∧
      ∃ O, SSA.RAV.outR (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem = some O ∧ none ∈ O := by
  obtain ⟨q, _, _, first, _, _, checked, _⟩ := workers_run
  have ok (n : Nat) : Allowed 2 ravWorkers.mem.dom (alternating n) := by
    unfold alternating cycle
    split <;> first | rfl | exact Finset.mem_singleton_self _
  have result := (stream_iff (first.symm ▸ workers_protected) (first.symm ▸ workers_aligned) ok).mp
    (checked .ra .conflict)
  refine ⟨⟨q, first, result⟩, ?_⟩
  rw [SSA.RAV.outR, ite_eq_right (no_faults points_closed workers_ready workers_aligned)]
  exact ⟨_, rfl, .inr ⟨divergence result, rfl⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
