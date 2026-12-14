module

public import Silmaril.Semantics.BrookesRA.Publication.Thms

/-! Fig. 4 and §7.1 of [Dvir, Kammar and Lahav](https://doi.org/10.1145/3715096).
A literal is a variant applied to the empty tuple. Evaluate both constructors
before interpreting the resulting label at the memory interface. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Expanded

attribute [local instance] Publication.byte_countable

abbrev Payload := Source.Product (fun _ : Fin 0 => Unit)
abbrev Label (n : Nat) := Source.Variant (fun _ : Fin n => Payload)

variable {L V Γ : Type} {M : Model} {n : Nat}

/-- The value interpretation of a label. -/
def tag (i : Fin n) : Label n := ⟨i, fun j => Fin.elim0 j⟩

/-- The computation interpretation of the same label. -/
def literal (i : Fin n) : Source.Term L V M Γ (Label n) :=
  Source.variant i (Source.tuple (fun j => Fin.elim0 j))

def loc (_ : Label 1) : Unit := ()
def byte (z : Label UInt8.size) : UInt8 := UInt8.ofFin z.1

/-- Assignment evaluates the location, then the stored value. The
ground-type identifications in §7.1 are pure projections at the effect. -/
def writer (M : Model) (v : UInt8) : Source.Term Unit UInt8 M Unit Unit :=
  fun γ => bind (literal (0 : Fin 1) γ) fun l =>
    bind (literal v.toFin γ) fun z => store (loc l) (byte z)

/-- Load expands to a read-only modifier with a separately evaluated
zero-argument tuple, in addition to the location label's payload. -/
def reader (M : Model) : Source.Term Unit UInt8 M Unit UInt8 :=
  fun γ => bind (literal (0 : Fin 1) γ) fun l =>
    bind (Source.tuple (F := fun _ : Fin 0 => UInt8) (fun i => Fin.elim0 i) γ)
      fun _ => rmw (loc l) (fun _ => none)

/-- The closed term (ℓ := v) ∥ ℓ? with all three literal occurrences expanded. -/
def race (M : Model) (v : UInt8) : Source.Term Unit UInt8 M Unit (Unit × UInt8) :=
  Source.fork (writer M v) (reader M)

/-- Every accepted word has this length. This does not assert existence. -/
def hasLength {X : Type} (P : Behavior L V M X) (k : Nat) : Prop :=
  ∀ t x, P.accepts t x → t.word.length = k

end Silmaril.Semantics.BrookesRA.Expanded
