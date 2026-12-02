module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible SlotRelated)
open Example18.OpenCall.Context.Coherent.Pool.Growing

/-- Closed memory-free code for parent continuations and newly born peers. -/
inductive Code : Source.Expr → Prop
  | result (r : Source.Result) : Code r.toExpr
  | discard (r : Source.Result) {tail : Source.Expr} : Code tail → Code (seq r.toExpr tail)

variable {target source : Program}

private def RelatedExpr (_ : Nat) (t s : Config) : Prop := t.1 = s.1 ∧ Code t.1

private theorem next {r : Nat} {t s out : Config} (held : RelatedExpr r t s)
    (actual : Edge target t out) :
    ∃ n r' back, Trace source n s back ∧ (n = 0 → r' < r) ∧ RelatedExpr r' out back ∧
      out.2 = t.2 ∧ back.2 = s.2 := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  obtain ⟨out, state⟩ := out
  obtain ⟨equal, code⟩ := held
  change a = b at equal
  subst b
  cases code with
  | result result =>
    have bad := Entry.Scheduled.running_primitive actual
    cases result <;> cases bad
  | @discard result tail held =>
    have edge := bind_edge (program := target) none result tail t
    have same : (tail, t) = (out, state) := Entry.Scheduled.primitive_unique edge actual
    obtain ⟨atOut, atState⟩ := Prod.mk.inj same
    subst out
    subst state
    have replay := allocation_step (bind_edge (program := source) none result tail s)
    exact ⟨1, r, (tail, s), ⟨tail, s, replay, rfl, rfl⟩, nofun, ⟨rfl, held⟩, rfl, rfl⟩

private theorem finish {r : Nat} {t s : Config} {v : Source.Result}
    (held : RelatedExpr r t s) (ready : t.1.toResult = some v) :
    ∃ n w back, Trace source n s (w.toExpr, back) ∧ True ∧ v = w ∧ t.2 = t.2 ∧ back = s.2 := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  have same : a = b := held.1
  subst b
  have closed : a = v.toExpr := by
    change a.toResult = some v at ready
    cases a <;> cases ready <;> rfl
  exact ⟨0, v, s, ⟨closed, rfl⟩, trivial, rfl, rfl, rfl⟩

private def component : Component target source Eq where
  world _ _ := True
  sim := {
    related := RelatedExpr
    state := fun _ => trivial
    finish := by
      intro _ _ _ _ held ready
      obtain ⟨n, w, back, trace, world, result, _, _⟩ := finish held ready
      exact ⟨w, n, back, trace, world, result⟩
    ready := by
      rintro _ ⟨a, t⟩ _ held running
      have code : Code a := held.2
      cases code with
      | result r => cases r <;> cases running
      | @discard r tail _ => exact ⟨(tail, t), allocation_step (bind_edge none r tail _)⟩
    advance := by
      intro _ _ _ _ held actual
      obtain ⟨n, r, back, run, rank, state, _, _⟩ := next held actual
      exact ⟨n, r, back, run, rank, state⟩ }
  effect t s t' s' := t' = t ∧ s' = s
  advance := next
  finish := by
    intro rank _ _ _ held ready
    exact finish (r := rank) held ready

/-- Keep the original finite component prefix. Every appended position
can host a closed memory-free parent continuation or child. -/
def extend (slots : Nat → Component target source Eq) (count i : Nat) : Component target source Eq :=
  if i < count then slots i else component

theorem extend_old (slots : Nat → Component target source Eq) {count i : Nat}
    (old : i < count) : extend slots count i = slots i := by simp [extend, old]

private theorem extend_fresh (slots : Nat → Component target source Eq) {count i : Nat}
    (fresh : ¬ i < count) : extend slots count i = component := by simp [extend, fresh]

theorem new_slot (slots : Nat → Component target source Eq) {count i r : Nat}
    {e : Source.Expr} {t s : Sparse.State} (fresh : count ≤ i) (code : Code e) :
    SlotRelated (extend slots count i) r (asThread e) (asThread e) t s := by
  rw [extend_fresh slots (Nat.not_lt.mpr fresh)]
  exact .inl ⟨e, e, rfl, rfl, rfl, code⟩

theorem compatible {slots : Nat → Component target source Eq} (compat : Compatible slots) (count : Nat) :
    Compatible (extend slots count) := by
  constructor
  · intro i j r a b t s t' s' apart effect held
    by_cases oldI : i < count
    · by_cases oldJ : j < count
      · rw [extend_old slots oldI] at effect
        rw [extend_old slots oldJ] at held ⊢
        exact compat.related apart effect held
      · rw [extend_fresh slots oldJ] at held ⊢
        exact held
    · rw [extend_fresh slots oldI] at effect
      change t' = t ∧ s' = s at effect
      obtain ⟨rfl, rfl⟩ := effect
      exact held
  · intro i j t s t' s' apart effect held
    by_cases oldI : i < count
    · by_cases oldJ : j < count
      · rw [extend_old slots oldI] at effect
        rw [extend_old slots oldJ] at held ⊢
        exact compat.world apart effect held
      · rw [extend_fresh slots oldJ]
        exact trivial
    · rw [extend_fresh slots oldI] at effect
      change t' = t ∧ s' = s at effect
      obtain ⟨rfl, rfl⟩ := effect
      exact held

theorem synchronous {slots : Nat → Component target source Eq} (sync : Synchronous slots) (count : Nat) :
    Synchronous (extend slots count) := by
  intro i r a b t s v held done
  by_cases old : i < count
  · rw [extend_old slots old] at held
    exact sync held done
  · rw [extend_fresh slots old] at held
    have equal : a = b := held.1
    exact ⟨v, equal ▸ done⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative
