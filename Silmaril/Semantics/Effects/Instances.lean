module

public import Silmaril.Semantics.Effects.Reachability
import Silmaril.Semantics.ElgotMonads.Thms
import Silmaril.Prelude.ChoiceMonad.Concrete.Thms

/-!
# Concrete Observer Instances

This file provides checked instances of effect and nondeterminism observers for
the standard monads in the library, plus examples of Elgot iteration observers.

## Option

`Option α` represents optional results: `some a` for a successful value, `none` for
"no value" / "failure" / "undefined".

**`none` is NOT divergence**: `Option` has no way to express non-termination; it only
distinguishes presence from absence. Divergence requires a separate monad such as
`Part` (which records whether a unique finite result exists) or a labeled sum type
such as `SumSetM {diverge} α`. Conflating `none` with divergence is unsound: the
bind laws for `Option` treat `none` as a strict error/zero (bind of none = none),
whereas divergence is an absence of *any* observation, including the absence of `none`.

Instances:
- `optionValsObserver`: `vals (some a) = {a}`, `vals none = ∅`. Exact bind.
- `optionNoneObserver`: `eff x = x.isNone`. The "hit none" Prop-valued effect.

## Except

`Except ε α` represents computations that may raise an error of type `ε`.
`Except.ok a` = success, `Except.error e` = failure with error `e`.

Instances:
- `exceptValsObserver`: `vals (ok a) = {a}`, `vals (error e) = ∅`.
- `exceptErrorsObserver`: `eff x = {e | x = Except.error e}` ∈ `Set ε`.
  Exact join law: `eff(x >>= f) = eff x ∪ ⋃ a ∈ vals x, eff(f a)`.

## NSet

`NSet α` is the genuine nonempty-set monad with bind `⋃ a ∈ s, f a`.
Since `NSet α` is always nonempty, the guarded lower law always applies.

## Elgot loop observer

The `Iterate` typeclass gives `iter : (A → m (B ⊕ A)) → A → m B` as the least-fixed-point
iteration. For `SetM`, `b ∈ iter f a ↔ Runs f a b` where `Runs` records finite successful
executions. The key Elgot fixpoint law is:
  `iter f a = f a >>= Sum.elim pure (iter f)`

**Divergence in SetM**: "divergence" at `a` under body `f` means `(iter f a).run = ∅`:
no finite run completes. This is *not* a labeled token in `SetM` — it is an implicit
absence. The `SumSetM {PUnit}` construction from `Examples.lean` provides labeled
divergence via `Sum.inr ()`.

**Fixed-point predicate vs divergence**: A term `x` satisfying `x >>= f = x` for some
`f : α → m α` is a *fixed point* of `f`, not necessarily divergent. For instance
`pure a >>= (fun _ => pure a) = pure a` is a fixed point (terminates). The divergence
observer (empty run set) is a semantic property of `iter`, not a syntactic fixed-point
condition.

Instances:
- `setMTerminationObserver`: `eff(iter f a) = True` iff `(iter f a).run.Nonempty`.
  This is the existing `setMNonemptyObserver` applied to iteration.
- `countDownExample`: a concrete terminating loop `f : ℕ → SetM (PUnit ⊕ ℕ)` where
  `f 0 = {Sum.inl ()}` and `f (n+1) = {Sum.inr n}`.
- `alwaysLoopExample`: a purely diverging loop where `(iter f a).run = ∅` for all `a`.
  Proves that the bind of such a loop satisfies `eff(iter f a >>= g) ≤ eff(iter f a)`.
-/

@[expose] public section

namespace Silmaril.Effects.Instances

open Silmaril.Elgot.Nondet (mem_bind_iff mem_pure_iff mem_pure mem_iter_iff fixpoint Runs)

universe u

/-! ## Option -/

section

/-- Reachable values of an `Option` computation. -/
def optionVals : ∀ {α : Type u}, Option α → Set α
  | none => ∅
  | some a => {a}

/-- For `Option`, the bind gives exact vals equality:
`vals(x >>= f) = ⋃ a ∈ vals x, vals(f a)`. -/
theorem option_vals_bind_exact {α β : Type u} (x : Option α) (f : α → Option β) :
    optionVals (x >>= f) = ⋃ a ∈ optionVals x, optionVals (f a) := by
  cases x with
  | none =>
    simp only [optionVals, Option.none_bind, Set.biUnion_empty]
  | some a =>
    simp only [optionVals, Option.some_bind, Set.biUnion_singleton]

/-- `Option` as a `ValsObserver` with `vals (some a) = {a}`, `vals none = ∅`.

The bind gives exact equality (not just ⊆), making both laws hold with equality.
The guarded lower bound holds because `vals (some a) = {a}` is nonempty:
any element of `⋂ a ∈ {a}, vals(f a) = vals(f a)` belongs to `vals(f a) = vals(some a >>= f)`. -/
def optionValsObserver : ValsObserver Option where
  vals := optionVals
  union_upper x f := (option_vals_bind_exact x f).le
  inter_lower_nonempty x f hn b hb := by
    rw [option_vals_bind_exact]
    cases x with
    | none => exact absurd hn (by simp [optionVals])
    | some a =>
      simp only [optionVals, Set.biUnion_singleton]
      exact (Set.mem_iInter₂.mp hb) a (Set.mem_singleton a)

/-- **`none` is not divergence**: a `none` result is a definite "no value" outcome
that propagates through bind (bind of none = none). Divergence would require the
computation not to have *any* observation, including the absence of a value.
An `Option` computation always terminates; it cannot model non-termination. -/
theorem option_none_is_error_not_divergence {α β : Type u} (f : α → Option β) :
    (none : Option α) >>= f = none :=
  rfl

/-- The "hit none" effect: `eff x = x.isNone = (x = none)`.

This is a Prop-valued effect in `E = Prop`. -/
def optionNoneEffect {α : Type u} (x : Option α) : Prop := x = none

/-- The "hit none" effect satisfies the join-upper law:
  `eff(x >>= f) → eff x ∨ ∃ a, eff(f a)`

If `x >>= f = none`, either `x = none` (arg fails) or `x = some a` and `f a = none`
(continuation fails). -/
def optionNoneObserver : EffectObserver Option Prop where
  eff x := x = none
  join_upper x f h := by
    -- h : x >>= f = none
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      simp only [Option.some_bind] at h
      exact Or.inr ⟨a, h⟩
  meet_lower x f h := by
    -- h : x = none ∧ ∀ a, f a = none
    obtain ⟨rfl, _⟩ := h
    rfl

end

/-! ## Except -/

section

/-- Reachable values of an `Except ε` computation. -/
def exceptVals : ∀ {ε α : Type u}, Except ε α → Set α
  | Except.error _ => ∅
  | Except.ok a => {a}

/-- Reachable error tokens of an `Except ε` computation. -/
def exceptErrors : ∀ {ε α : Type u}, Except ε α → Set ε
  | Except.error e => {e}
  | Except.ok _ => ∅

/-- For `Except ε`, the bind gives exact vals equality:
`vals(x >>= f) = ⋃ a ∈ vals x, vals(f a)`. -/
theorem except_vals_bind_exact {ε α β : Type u} (x : Except ε α) (f : α → Except ε β) :
    exceptVals (x >>= f) = ⋃ a ∈ exceptVals x, exceptVals (f a) := by
  cases x with
  | error e => simp [exceptVals, Except.bind]
  | ok a => simp [exceptVals, Except.bind, Set.biUnion_singleton]

/-- `Except ε` as a `ValsObserver`. -/
def exceptValsObserver (ε : Type u) : ValsObserver (Except ε) where
  vals := exceptVals
  union_upper x f := (except_vals_bind_exact x f).le
  inter_lower_nonempty x f hn b hb := by
    rw [except_vals_bind_exact]
    cases x with
    | error e => exact absurd hn (by simp [exceptVals])
    | ok a =>
      simp only [exceptVals, Set.biUnion_singleton]
      exact (Set.mem_iInter₂.mp hb) a (Set.mem_singleton a)

/-- **Exact error join law**:
  `errors(x >>= f) = errors x ∪ ⋃ a ∈ vals x, errors(f a)`

- If `x = error e`: `errors(error e >>= f) = {e} = {e} ∪ ⋃ a ∈ ∅, errors(f a)`.
- If `x = ok a`: `errors(f a) = ∅ ∪ ⋃ a ∈ {a}, errors(f a) = errors(f a)`. -/
theorem except_errors_exact {ε α β : Type u} (x : Except ε α) (f : α → Except ε β) :
    exceptErrors (x >>= f) =
      exceptErrors x ∪ ⋃ a ∈ exceptVals x, exceptErrors (f a) := by
  cases x with
  | error e =>
    simp only [Except.bind, exceptErrors, exceptVals, Set.biUnion_empty, Set.union_empty]
  | ok a =>
    simp only [Except.bind, exceptErrors, exceptVals, Set.empty_union, Set.biUnion_singleton]

/-- `Except ε` has an error effect observer valued in `Set ε`.

The `join_upper` and `meet_lower` laws follow from `except_errors_exact` via the
exact equality, together with the unrestricted index bound. -/
def exceptErrorsObserver (ε : Type u) : EffectObserver (Except ε) (Set ε) where
  eff := exceptErrors
  join_upper x f := by
    rw [except_errors_exact x f]
    calc exceptErrors x ∪ ⋃ a ∈ exceptVals x, exceptErrors (f a)
        ⊆ exceptErrors x ∪ ⋃ a : _, exceptErrors (f a) := by
          apply Set.union_subset_union_right
          apply Set.biUnion_subset_iUnion
  meet_lower x f := by
    calc exceptErrors x ∩ ⋂ a, exceptErrors (f a)
        ⊆ exceptErrors x := Set.inter_subset_left
      _ ⊆ exceptErrors x ∪ ⋃ a ∈ exceptVals x, exceptErrors (f a) :=
          Set.subset_union_left
      _ = exceptErrors (x >>= f) := (except_errors_exact x f).symm

/-- `Except ε` has a reachable effect observer with the exact error bound.
The reachable join-upper is tighter: it ranges over `vals x` only. -/
def exceptReachableErrorsObserver (ε : Type u) : ReachableEffectObserver (Except ε) (Set ε) where
  eff := exceptErrors
  vals := exceptVals
  reachable_join_upper x f := by
    rw [except_errors_exact x f]
  reachable_meet_lower x f := by
    calc exceptErrors x ∩ ⋂ a ∈ exceptVals x, exceptErrors (f a)
        ⊆ exceptErrors x := Set.inter_subset_left
      _ ⊆ exceptErrors x ∪ ⋃ a ∈ exceptVals x, exceptErrors (f a) :=
          Set.subset_union_left
      _ = exceptErrors (x >>= f) := (except_errors_exact x f).symm

end

/-! ## NSet -/

section

open Silmaril.NSet

/-- `NSet` as a `ValsObserver` with `vals s = (s : Set α)`.

The bind `NSet.bind s f` satisfies `(NSet.bind s f : Set _) = ⋃ a ∈ (s : Set _), (f a : Set _)`
by `NSet.coe_bind`. Since `NSet α` is always nonempty, the guarded lower bound always applies. -/
def nsetValsObserver : ValsObserver NSet where
  vals s := (s : Set _)
  union_upper s f b hb := by
    rwa [NSet.coe_bind]
  inter_lower_nonempty s f ⟨a, ha⟩ b hb := by
    rw [NSet.coe_bind]
    exact ⟨a, ha, (Set.mem_iInter₂.mp hb) a ha⟩

/-- NSet vals bind is exact. -/
theorem nset_vals_bind_exact {α β : Type u} (s : NSet α) (f : α → NSet β) :
    (nsetValsObserver.vals (s >>= f) : Set β) =
    ⋃ a ∈ (nsetValsObserver.vals s : Set α), nsetValsObserver.vals (f a) :=
  NSet.coe_bind s f

/-- Since every `NSet` is nonempty, the guarded lower bound always applies. -/
theorem nset_inter_lower_always {α β : Type u} (s : NSet α) (f : α → NSet β) :
    ⋂ a ∈ (nsetValsObserver.vals s : Set α), nsetValsObserver.vals (f a) ⊆
    nsetValsObserver.vals (s >>= f) :=
  nsetValsObserver.inter_lower_nonempty s f s.nonempty

end

/-! ## Elgot iteration observer -/

section

/-!
### Iteration API review

The key APIs from `Silmaril.Semantics.ElgotMonads.Thms`:
- `Elgot.Iterate.iter`: the iteration operator
- `Elgot.Nondet.mem_iter_iff`: `b ∈ₘ iter f a ↔ Runs f a b`
- `Elgot.Nondet.fixpoint`: `iter f = fun a ↦ f a >>= Sum.elim pure (iter f)`
- `Elgot.Nondet.naturality`: `(iter f >=> g) = iter (mapReturn f g)`
- `Runs.done`: `Sum.inl b ∈ₘ f a → Runs f a b`
- `Runs.more`: `Sum.inr a' ∈ₘ f a → Runs f a' b → Runs f a b`

For `SetM`:
- `(iter f a).run = {b | Runs f a b}` (finite successful executions).
- **Divergence in SetM** = `(iter f a).run = ∅`: no finite run completes.
  This is an *implicit* absence, not a labeled token.
  It cannot be distinguished from "no initial steps" without examining `f a`.

**Comparison with `SumSetM {PUnit}`**: if `f : A → SumSetM PUnit (B ⊕ A)` can
produce `Sum.inr ()` as a labeled "step timed out/diverged" outcome, the observer
`sumSetMExtendedValsObserver PUnit` tracks it explicitly. This is distinct from
`SetM`, where `Sum.inr ()` would be a *recursive call* (not a termination token).
-/

/-- The **termination effect** for `SetM`: `eff(iter f a) = (iter f a).run.Nonempty`.
This is `setMNonemptyObserver` applied to the result of iteration. -/
theorem setM_iter_nonempty_iff {A B : Type u} (f : A → _root_.SetM (B ⊕ A)) (a : A) :
    (Silmaril.Effects.Examples.setMNonemptyObserver.eff (iter f a) : Prop) ↔
    ∃ b, Runs f a b := by
  simp only [Silmaril.Effects.Examples.setMNonemptyObserver, EffectObserver.eff,
             JoinUpperObserver.eff, EffectMap.eff, Set.Nonempty]
  constructor
  · exact fun ⟨b, hb⟩ => ⟨b, mem_iter_iff f a b |>.mp hb⟩
  · exact fun ⟨b, hb⟩ => ⟨b, mem_iter_iff f a b |>.mpr hb⟩

/-- The fixpoint equation for `SetM` iteration (from `LawfulElgotMonad.fixpoint`):
  `iter f a = f a >>= Sum.elim pure (iter f)`

This shows that one step of `f` unfolds the iteration: normal results (`Sum.inl b`)
return `b` immediately, and recursive calls (`Sum.inr a'`) continue with `iter f a'`. -/
theorem setM_iter_fixpoint {A B : Type u} (f : A → _root_.SetM (B ⊕ A)) :
    iter f = fun a ↦ f a >>= Sum.elim pure (iter f) :=
  fixpoint f

/-!
### Concrete loop examples
-/

/-- A **terminating countdown**: the loop body decrements a counter, terminating at 0.
`countDown 0 = {Sum.inl ()}` (return), `countDown (n+1) = {Sum.inr n}` (recurse).

This is a nontrivial Elgot iteration: the fixpoint equation unfolds to a finite chain
`iter countDown 3 = countDown 3 >>= Sum.elim pure (iter countDown)
                  = {Sum.inr 2} >>= ... = iter countDown 2 = ...
                  = iter countDown 0 = {()}` -/
def countDown : Nat → _root_.SetM (PUnit ⊕ Nat)
  | 0 => { run := {Sum.inl ()} }
  | n + 1 => { run := {Sum.inr n} }

/-- The countdown terminates at 0 with `()`. -/
theorem runs_countDown_zero : Runs countDown 0 () :=
  Runs.done (by simp [countDown, SetM.run])

/-- The countdown from `n+1` runs by decrementing. -/
theorem runs_countDown_succ (n : Nat) (h : Runs countDown n ()) :
    Runs countDown (n + 1) () :=
  Runs.more (by simp [countDown, SetM.run]) h

/-- Countdown from any `n` terminates with `()` (inductive). -/
theorem runs_countDown_all (n : Nat) : Runs countDown n () := by
  induction n with
  | zero => exact runs_countDown_zero
  | succ n ih => exact runs_countDown_succ n ih

/-- The iteration of countdown from `n` has `()` in its run set. -/
theorem iter_countDown_nonempty (n : Nat) :
    PUnit.unit ∈ₘ iter countDown n :=
  (mem_iter_iff countDown n ()).mpr (runs_countDown_all n)

/-- A **purely diverging loop**: the loop body always recurses, never returning.
`alwaysLoop a = {Sum.inr a}` for all `a`. -/
def alwaysLoop {A : Type u} : A → _root_.SetM (PUnit ⊕ A) :=
  fun a => { run := {Sum.inr a} }

/-- **No `Runs` for `alwaysLoop`**: no finite run of `alwaysLoop` ever reaches a result. -/
theorem not_runs_alwaysLoop {A : Type u} (a : A) (b : PUnit) :
    ¬ Runs (alwaysLoop (A := A)) a b := by
  intro h
  induction h with
  | done h =>
    simp [alwaysLoop, SetM.run] at h
    exact h.elim (fun h => Sum.noConfusion h)
  | more h _ ih => exact ih

/-- **Iteration of `alwaysLoop` has empty run set**: no terminating execution exists.
This demonstrates "divergence" in `SetM` as an implicit empty outcome set. -/
theorem iter_alwaysLoop_empty {A : Type u} (a : A) :
    (iter (alwaysLoop (A := A)) a).run = ∅ := by
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  exact not_runs_alwaysLoop a b ((mem_iter_iff alwaysLoop a b).mp h)

/-!
### Fixed-point predicate vs divergence

The equation `x >>= f = x` for `f : α → m α` is a *fixed-point condition*, not
evidence of divergence. Divergence in `SetM` is `(iter body a).run = ∅`, which
characterises the absence of terminating paths.

Example of a *terminating* fixed point for SetM: `pure a >>= (fun _ => pure a) = pure a`.
This is a fixed point, but `pure a` has a nonempty run set, so it is not divergent.
-/

/-- The trivial fixed point: `pure a >>= (fun _ => pure a) = pure a`.
This shows that fixed-point equations do NOT imply divergence. -/
theorem option_trivial_fixed_point {A : Type u} (a : A) :
    (pure a : _root_.SetM A) >>= (fun _ => pure a) = pure a := by
  apply Silmaril.Elgot.Nondet.ext
  intro b
  simp [mem_bind_iff, mem_pure_iff]

/-- The iteration of `alwaysLoop` satisfies a fixed-point equation:
`iter alwaysLoop a = alwaysLoop a >>= Sum.elim pure (iter alwaysLoop)`.
(This is just the fixpoint law; the fixed-point here does not give new information
over the empty run set.) -/
theorem iter_alwaysLoop_fixpoint {A : Type u} (a : A) :
    iter (alwaysLoop (A := A)) a =
    alwaysLoop a >>= Sum.elim pure (iter alwaysLoop) :=
  congr_fun (setM_iter_fixpoint alwaysLoop) a

/-- For `iter alwaysLoop`, bind preservation from `setMNonemptyObserver`: the
nonemptiness effect satisfies `eff(iter alwaysLoop a >>= g) ≤ eff(iter alwaysLoop a)`.
Since `(iter alwaysLoop a).run = ∅`, both sides are `False` (the bind of empty is empty). -/
theorem iter_alwaysLoop_bind_effect {A B : Type u}
    (g : PUnit → _root_.SetM B) (a : A) :
    ¬ (iter (alwaysLoop (A := A)) a >>= g).run.Nonempty := by
  intro ⟨b, hb⟩
  obtain ⟨c, hc, _⟩ := mem_bind_iff.mp hb
  rw [iter_alwaysLoop_empty] at hc
  exact absurd hc (Set.not_mem_empty _)

/-- The naturality law of Elgot monads applied to `SetM`:
  `(iter f >=> g) = iter (mapReturn f g)`
This shows that the composition of iteration with a continuation `g` is itself an
iteration, with a modified body. This is the key "bind preservation" law for iteration.
-/
theorem setM_iter_naturality {A B C : Type u}
    (f : A → _root_.SetM (B ⊕ A)) (g : B → _root_.SetM C) :
    (iter f >=> g) = Silmaril.Elgot.iter (Silmaril.Elgot.mapReturn f g) :=
  Silmaril.Elgot.Nondet.naturality f g

end

end Silmaril.Effects.Instances

end -- expose
