module

public import Silmaril.Semantics.Brookes.While.Defs
public import Silmaril.Semantics.Brookes.Iteration.Thms
public import Mathlib.Logic.Relation

public section

namespace Silmaril.Proofs.Semantics.Brookes.While

open Silmaril.Semantics.Brookes Silmaril.Semantics.Brookes.While

universe u v

variable {Store : Type u} {A : Type v} {s t : Store}
variable {g : Behavior Store Bool} {body : Command Store}

theorem branch_completes_iff {yes no : Behavior Store A} {a : A} :
    (branch g yes no).completes s t a ↔
      (∃ m, g.completes s m true ∧ yes.completes m t a) ∨
      (∃ m, g.completes s m false ∧ no.completes m t a) := by
  rw [branch, Behavior.bind_completes_iff]
  constructor
  · rintro ⟨m, b, hg, ha⟩
    cases b
    · exact .inr ⟨m, hg, ha⟩
    · exact .inl ⟨m, hg, ha⟩
  · rintro (⟨m, hg, ha⟩ | ⟨m, hg, ha⟩)
    · exact ⟨m, true, hg, ha⟩
    · exact ⟨m, false, hg, ha⟩

private theorem unfold_round (g : Behavior Store Bool) (body : Command Store)
    (k : Unit → Command Store) :
    Behavior.unfoldLoop (round g body) k () =
      branch g (Command.seq body (k ())) Command.skip := by
  unfold Behavior.unfoldLoop round branch
  rw [Behavior.bind_assoc]
  apply congrArg (Behavior.bind g)
  funext b
  cases b <;> simp [Behavior.ret_bind, Behavior.bind_assoc, Command.seq, Command.skip]

theorem loop_unfold (g : Behavior Store Bool) (body : Command Store) :
    loop g body = branch g (Command.seq body (loop g body)) Command.skip :=
  (congrFun (Behavior.iterate_unfold (round g body)).symm ()).trans (unfold_round g body _)

theorem loop_least {k : Command Store}
    (h : branch g (Command.seq body k) Command.skip ≤ k) : loop g body ≤ k := by
  apply Behavior.iterate_least (round g body) (fun _ => k) _ ()
  rintro ⟨⟩
  rwa [unfold_round]

private theorem unroll_completes {k : Command Store} :
    (branch g (Command.seq body k) Command.skip).completes s t () ↔
      (∃ r, continues g body s r ∧ k.completes r t ()) ∨ g.completes s t false := by
  simp only [branch_completes_iff, Command.seq_completes_iff, Command.skip, Behavior.ret,
    Behavior.atomic_completes_iff, continues]
  constructor
  · rintro (⟨m, hg, r, hb, hk⟩ | ⟨_, hg, rfl, _⟩)
    · exact .inl ⟨r, ⟨m, hg, hb⟩, hk⟩
    · exact .inr hg
  · rintro (⟨r, ⟨m, hg, hb⟩, hk⟩ | hg)
    · exact .inl ⟨m, hg, r, hb, hk⟩
    · exact .inr ⟨t, hg, rfl, True.intro⟩

theorem loop_completes_iff :
    (loop g body).completes s t () ↔
      ∃ r, Relation.ReflTransGen (continues g body) s r ∧ g.completes r t false := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => exact h.elim
    | succ n ih =>
      change (Behavior.unfoldLoop (round g body) (Behavior.approx (round g body) n) ()).completes
        s t () at h
      rw [unfold_round, unroll_completes] at h
      rcases h with ⟨r, step, rest⟩ | exit
      · obtain ⟨z, path, exit⟩ := ih rest
        exact ⟨z, path.head step, exit⟩
      · exact ⟨s, .refl, exit⟩
  · rintro ⟨r, path, exit⟩
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => rw [loop_unfold, unroll_completes]; exact .inr exit
    | head step _ ih => rw [loop_unfold, unroll_completes]; exact .inl ⟨_, step, ih⟩

theorem loop_test_skip_completes_iff {p : Store → Bool} :
    (loop (test p) Command.skip).completes s t () ↔ t = s ∧ p s = false := by
  rw [loop_completes_iff]
  constructor
  · rintro ⟨r, path, exit⟩
    have same : r = s := by
      clear exit
      induction path with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨m, read, idle⟩ := step
        exact (Behavior.atomic_completes_iff.mp idle).1.symm.trans
          ((Behavior.atomic_completes_iff.mp read).1.trans ih)
    subst r
    obtain ⟨eq, result⟩ := Behavior.atomic_completes_iff.mp exit
    exact ⟨eq, result.symm⟩
  · rintro ⟨eq, result⟩
    exact ⟨s, .refl, Behavior.atomic_completes_iff.mpr ⟨eq, result.symm⟩⟩

theorem guard_interference {p : Store → Bool} {yes no peer : Command Store} {m : Store}
    (sample : p s = true) (other : peer.completes s m ()) (arm : yes.completes m t ()) :
    (Command.parallel (branch (test p) yes no) peer).completes s t () := by
  have read : (test p).completes s s true :=
    Behavior.atomic_completes_iff.mpr ⟨rfl, sample.symm⟩
  have left : (branch (test p) yes no).accepts [(s, s), (m, t)] () :=
    Behavior.bind_accepts_iff.mpr ⟨[(s, s)], [(m, t)], true, read, arm, .refl _⟩
  exact Command.parallel_completes_iff.mpr
    ⟨_, [(s, m)], [(s, s), (s, m), (m, t)], left, other,
      .left _ (.right _ (.left _ .nil)), .cons (.cons (.cons (.nil _)))⟩

theorem byte_interference :
    let write := fun v : UInt8 => effect (fun _ t => t = v)
    let check := branch (test fun x => x == 0) (write 2) Command.skip
    (Command.parallel check (write 1)).completes 0 2 () ∧
      ¬(Command.seq check (write 1)).completes 0 2 () ∧
      ¬(Command.seq (write 1) check).completes 0 2 () := by
  refine ⟨guard_interference (m := 1) rfl
    (Behavior.atomic_completes_iff.mpr rfl) (Behavior.atomic_completes_iff.mpr rfl), ?_⟩
  simp [Command.seq_completes_iff, branch_completes_iff, test, effect, Command.skip,
    Behavior.ret, Behavior.atomic_completes_iff]

end Silmaril.Proofs.Semantics.Brookes.While
