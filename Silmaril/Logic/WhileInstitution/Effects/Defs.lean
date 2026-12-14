module

public import Init

/-! # Shared access observations for WHILE executions -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Effects

inductive Kind where
  | read
  | write

/-- The resource must also agree for two accesses to conflict. -/
def Kind.clashes (a b : Kind) : Prop := a = .write ∨ b = .write

/-- The observed shared access occurrences of one execution. `before` is
the strict order relevant to races, restricted to these occurrences. -/
structure Execution (T R : Type) where
  Event : Type
  thread : Event → T
  kind : Event → Kind
  resource : Event → R
  before : Event → Event → Prop
  irrefl : ∀ e, ¬ before e e
  trans : ∀ {e f g}, before e f → before f g → before e g

universe u
variable {I : Type u} {T R S : Type}

namespace Execution

def Accesses (p : Execution T R) (k : Kind) (x : R) : Prop :=
  ∃ e, p.kind e = k ∧ p.resource e = x

def Conflict (p : Execution T R) (x : R) (e f : p.Event) : Prop :=
  p.resource e = x ∧ p.resource f = x ∧ (p.kind e).clashes (p.kind f)

/-- Distinct threads exclude self-pairs even when the order is empty. -/
def Concurrent (p : Execution T R) (e f : p.Event) : Prop :=
  p.thread e ≠ p.thread f ∧ ¬ p.before e f ∧ ¬ p.before f e

def Race (p : Execution T R) (x : R) : Prop :=
  ∃ e f, p.Conflict x e f ∧ p.Concurrent e f

def rename (f : R → S) (p : Execution T R) : Execution T S :=
  { p with resource := f ∘ p.resource }

end Execution

/-- Restrict admissible indices while keeping their observations fixed. -/
def Refines (A B : I → Prop) : Prop := ∀ ⦃i⦄, A i → B i

variable (o : I → Execution T R) (A : I → Prop)

def May (k : Kind) (x : R) : Prop :=
  ∃ i, A i ∧ (o i).Accesses k x

/-- Each admitted execution supplies its own witness. Vacuous on an empty domain. -/
def Must (k : Kind) (x : R) : Prop :=
  ∀ i, A i → (o i).Accesses k x

def MayRace (x : R) : Prop := ∃ i, A i ∧ (o i).Race x

def RaceFree (x : R) : Prop := ¬ MayRace o A x

abbrev Footprint (T R : Type) := T → Kind → R → Prop

/-- Union of per-thread accesses, forgetting event order and co-occurrence. -/
def footprint : Footprint T R := fun t k x =>
  ∃ i, A i ∧ ∃ e, (o i).thread e = t ∧ (o i).kind e = k ∧ (o i).resource e = x

def Footprint.Included (F G : Footprint T R) : Prop :=
  ∀ ⦃t k x⦄, F t k x → G t k x

/-- Soundness obligation for a supplied static summary. -/
def Covers (F : Footprint T R) : Prop := (footprint o A).Included F

/-- Conservatively treat all distinct threads as potentially parallel. -/
def StaticMayRace (F : Footprint T R) (x : R) : Prop :=
  ∃ t u a b, t ≠ u ∧ a.clashes b ∧ F t a x ∧ F u b x

def Footprint.rename (f : R → S) (F : Footprint T R) : Footprint T S :=
  fun t k y => ∃ x, F t k x ∧ f x = y

end Silmaril.Logic.WhileInstitution.Effects
