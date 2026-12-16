module

public import Silmaril.SSA.PowersetSyntax.Typing

/-!
# A two-valued test for the bare entailment schemas

This test forgets term arguments and binders entirely. It will rule
out finite proofs. It is *not* an interpretation of the SSA data
types or a model of the heap instructions.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

variable {S : SSA.Sig} {D : Language S}

/-- Set every atom and cell to false, every equality to true, and
interpret separation by conjunction. Both quantifiers act as identity. -/
def Form.test {Δ : List D.Kind} : Form D Δ → Prop
  | .bot | .atom .. | .cell .. => False
  | .top | .emp | .eq .. => True
  | .bin .and U V | .bin .star U V => U.test ∧ V.test
  | .bin .or U V => U.test ∨ V.test
  | .bin .imp U V | .bin .wand U V => U.test → V.test
  | .bind _ U => U.test

/-- Empty in the set interpretation of the data type zero. -/
def Form.exZero (D : Language S) (Δ : List D.Kind) : Form D Δ :=
  (Form.emp : Form D (.inl .zero :: Δ)).ex

/-- Additional sequents may respect the test. In particular any table
of extra pure value equalities does. -/
def RespectsTest (A : Sequents D) : Prop :=
  ∀ {Δ} {U V : Form D Δ}, A U V → U.test → V.test

end Silmaril.SSA.PowersetSyntax
