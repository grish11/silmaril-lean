module

public import Silmaril.Semantics.BrookesRA.Publication.Defs

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Publication.Proofs

open Classical
attribute [local instance] byte_countable
variable {M : Model}

theorem initial : Initial zero start := by
  refine ⟨⟨init, by simp [start]⟩, ?_, ?_, ?_⟩
  · simp [start, init, Message.valid, Message.time, zero]; decide +kernel
  · simp [start, init]
  · intro l
    exact ⟨init, ⟨by simp [start], Subsingleton.elim ..⟩,
      fun _ h => Finset.mem_singleton.mp h.1⟩

theorem permitted (v : UInt8) : Release zero start (release v) := by
  refine ⟨by simp [Message.valid, Message.time, release, one]; decide +kernel,
    by simp [Message.time, release, zero, one]; decide +kernel, ?_, ?_⟩
  · funext l
    cases l
    simp [release, Message.time]
  · simp [start, Message.apart, Message.time, init, release, zero]

theorem writer_hits (m : M.hasConcrete) (v : UInt8) :
    Hits (writer M v ()) zero start one (finish v) () := by
  have w := initial_wellFormed initial
  have h := initial_down initial
  unfold writer Source.assign Source.var
  refine bind_hits m (ret_hits w h ()) ?_
  refine bind_hits m (ret_hits w h v) ?_
  exact store_hits w h (permitted v)

theorem reader_hits (m : M.hasConcrete) {μ : Memory Unit UInt8} {a : View Unit}
    {n : Message Unit UInt8} (w : WellFormed μ) (ha : down a μ)
    (hn : n ∈ μ) (visible : a n.loc ≤ n.time) :
    Hits (reader M ()) a μ (join a n.view) μ n.val := by
  unfold reader Source.modify Source.var Source.tuple
  refine bind_hits m (ret_hits w ha ()) ?_
  refine bind_hits m (ret_hits w ha (fun i : Fin 0 => Fin.elim0 i)) ?_
  exact readonly_hits m w ha hn visible (fun _ => none) rfl

/-- After the release the reader can acquire the new byte. -/
theorem published (m : M.hasConcrete) (v : UInt8) :
    Hits (race M v ()) zero start one (finish v) ((), v) := by
  have r := permitted v
  have w := release_wellFormed (initial_wellFormed initial) (initial_down initial) r
  have h := down_insert (n := release v) (initial_down initial)
  have k := reader_hits m w h (Finset.mem_insert_self ..) r.later.le
  have eq : join zero (release v).view = one := funext fun _ => max_eq_right r.later.le
  rw [eq] at k
  exact parallel_hits m (writer_hits m v) k le_rfl

/-- With the same schedule the reader may still see the initial byte.
Joining the fork preserves the writer's later pointer. -/
theorem stale (m : M.hasConcrete) (v : UInt8) :
    Hits (race M v ()) zero start one (finish v) ((), 0) := by
  have r := permitted v
  have w := release_wellFormed (initial_wellFormed initial) (initial_down initial) r
  have h := down_insert (n := release v) (initial_down initial)
  have k := reader_hits (n := init) m w h (by simp [start]) le_rfl
  have eq : join zero init.view = zero := funext fun _ => max_self _
  rw [eq] at k
  have valid : Valid (segment zero (finish v) one (finish v)) := by
    have s := idle_valid w h
    refine ⟨s.nonempty, s.steps, s.gaps, h, release_down (initial_down initial) r,
      release_grows r, ?_⟩
    simp [segment, own]
  have caught : Hits (reader M ()) zero (finish v) one (finish v) 0 :=
    (reader M ()).stable k (concrete_rule m (.forward (release_grows r))) valid
  exact parallel_hits m (writer_hits m v) caught le_rfl

end Silmaril.Semantics.BrookesRA.Publication.Proofs
