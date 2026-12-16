module

public import Silmaril.SSA.CalculusInstitution.KleisliImageEquivalence
public import Silmaril.SSA.CalculusInstitution.ModelTransport

/-! # Equational consequence on the Kleisli image of the Freyd institutions -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory Silmaril.Logic.Institution
open _root_.SSA (Sig Eff Distributive)

universe u v d
variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {L L' : Language.{1, 0, 0} Sig} (F : Fragment.{v, v, u, d} L)

/-- An arbitrary evaluator could inspect the implementation of its effects.
It suffices to check isomorphism invariance on *native* equations. -/
def Invariant : Prop :=
  ∀ {S : Sig} {I J : Categorical V S}, ModelIso I J → ∀ p : Equation L S,
    (F.categoricalIsos V).Holds J p ↔ (F.categoricalIsos V).Holds I p

theorem iter_invariant (ε : Eff) : Invariant V (iter ε) :=
  fun e p => e.direct_iff p.lhs p.rhs

theorem pure_invariant : Invariant V pure :=
  fun e p => e.pure_iff p.lhs p.rhs

theorem lab_invariant : Invariant V lab :=
  fun e p => e.label_iff p.lhs p.rhs

variable {V F}

theorem Invariant.inherited (h : Invariant V F) (a : Lowering L' L) :
    Invariant V (a.inherited F) :=
  fun e p => h e (a.equation _ p)

variable (V F)

theorem lexical_invariant : Invariant V lexical :=
  Invariant.inherited (lab_invariant V) regionToLabel
theorem strict_invariant : Invariant V strictRegion :=
  Invariant.inherited (lexical_invariant V) strictToRegion
theorem anf_invariant : Invariant V anfRegion :=
  Invariant.inherited (lexical_invariant V) anfToRegion
theorem program_invariant : Invariant V program :=
  Invariant.inherited (lexical_invariant V) programToRegion

/-- Use all interpretations and all interpretation isomorphisms on
representable backgrounds. -/
abbrev represented := F.withIsos (underlying V)

def toMonadic : Inst.CoHom (represented V F).inst (F.monadicIsos V).inst :=
  F.reindexIsos (underlying V) (kleisli V)

variable {V F} (h : Invariant V F) {S : Sig}
include h

/-- Representations can be chosen by the caller. The link need not be injective. -/
theorem sat_realize (I : Categorical V S) (r : Representation I.bg.toIndexedFreyd)
    (p : Sentence L S) :
    ((F.monadicIsos V).room S).Sat (realize I r) p ↔ ((F.categoricalIsos V).room S).Sat I p :=
  h ((comparison I r).restrict p.link) p.equation

theorem sat_recover (I : Image V S) (p : Sentence L S) :
    ((F.monadicIsos V).room S).Sat (recover I) p ↔ ((represented V F).room S).Sat I p :=
  sat_realize h ((includeImage V S).obj I) I.bg.property.choose p

/-- The reverse comorphism is the identity on signatures and sentences.
Its model action is reconstruction, including the conjugation of arrows. -/
noncomputable def fromMonadic : Inst.CoHom (F.monadicIsos V).inst (represented V F).inst :=
  Semantics.comorphism _ _ (fun _ => id) (reconstruction V)
    (fun _ I p => (sat_recover h I p.native).symm)

/-- The two institutions have identical consequence with arbitrary premises. -/
theorem entails_iff (Γ : Set (Sentence L S)) (p : Sentence L S) :
    ((F.monadicIsos V).room S).Entails Γ p ↔ ((represented V F).room S).Entails Γ p :=
  ⟨fun a I b => (sat_recover h I p).mp (a (recover I) (fun q hq => (sat_recover h I q).mpr (b q hq))),
    fun a M => a ((toImage V S).obj M)⟩

/-- Read the result in the original categorical model groupoid. No condition
on the primitive interpretation appears in the test. -/
theorem monadic_entails_iff (Γ : Set (Sentence L S)) (p : Sentence L S) :
    ((F.monadicIsos V).room S).Entails Γ p ↔ ∀ I : Categorical V S,
      Representable I.bg.toIndexedFreyd → (∀ q ∈ Γ, ((F.categoricalIsos V).room S).Sat I q) →
      ((F.categoricalIsos V).room S).Sat I p :=
  (entails_iff h Γ p).trans
    ⟨fun a I r => a ⟨⟨I.bg, r⟩, I.interp⟩, fun a I => a ((includeImage V S).obj I) I.bg.property⟩

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
