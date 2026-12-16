module

public import Silmaril.SSA.Isotope.Thms
public import Silmaril.SSA.Isotope.Institution.Relational.LetCase.Thms
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Defs

/-!
# Selected typing derivations for nested λSSA

The calculus follows Jad Ghalayini and Neel Krishnaswami. This extension
relabels the actual Isotope derivations, including all internal CFG types.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Isotope.Institution.Relational.LetCase (Program)
open Morphism.CaseSSA (ofScoped)

variable {τ ε : Type} [TypeFormers τ] (P : InstrSig τ ε)
  {n k : Nat} (β : BoundCtx τ n) (L : Fin k → τ) (A : τ)

/-- The value operand of a region constructor with its exact LetCase derivation. -/
abbrev Argument :=
  Σ t : {t : LambdaSSA.Tm P.Instr // t.Scoped n},
    LetCase.LocallyNameless.Derivation P.Instr .nil β (ofScoped t.val t.property) A

/-- Scoped de Bruijn terms and positional LetCase terms have the same witnesses. -/
def Argument.positional : Argument P β A ≃ Program P (Ctx.nil (ν := Empty)) ⟨n, β, A⟩ :=
  Equiv.sigmaCongrLeft (β := fun x => LetCase.LocallyNameless.Derivation P.Instr .nil β x A)
    (Morphism.CaseSSA.scopedEquiv P.Instr n).symm

/-- A native region and a specified data-valued derivation. -/
abbrev Binary := Σ r : LambdaSSA.Region P.Instr, LambdaSSA.Region.Derivation P.Instr L β r

variable {P β L A} {Q : InstrSig τ ε} {B : τ}

def Argument.map (g : P ⟶ Q) (x : Argument P β A) : Argument Q β A :=
  (positional Q β A).symm (Program.translate g (positional P β A x))

namespace Binary

def br (i : Fin k) (x : Argument P β (L i)) : Binary P β L :=
  ⟨.br i x.1, .br i x.1.2 x.2⟩

def let₁ (x : Argument P β A) (b : Binary P (.snoc β A) L) : Binary P β L :=
  ⟨.let₁ x.1 b.1, .let₁ x.1.2 x.2 b.2⟩

def let₂ (x : Argument P β (product A B)) (b : Binary P (.snoc (.snoc β A) B) L) : Binary P β L :=
  ⟨.let₂ x.1 b.1, .let₂ x.1.2 x.2 b.2⟩

def case (x : Argument P β (coprod A B)) (l : Binary P (.snoc β A) L) (r : Binary P (.snoc β B) L) :
    Binary P β L :=
  ⟨.case x.1 l.1 r.1, .case x.1.2 x.2 l.2 r.2⟩

def cfg {c : Nat} (R : Fin c → τ) (e : Binary P β (Isotope.SSA.FiniteSum.append R L))
    (b : (i : Fin c) → Binary P (.snoc β (R i)) (Isotope.SSA.FiniteSum.append R L)) : Binary P β L :=
  ⟨.cfg e.1 c (fun i => (b i).1), .cfg R e.2 (fun i => (b i).2)⟩

/-- Rebuild every constructor using the translated operands and unchanged
binder and block types. In particular this never re-infers a typing. -/
def relabel (g : P ⟶ Q) :
    {n k : Nat} → {β : BoundCtx τ n} → {L : Fin k → τ} → {r : LambdaSSA.Region P.Instr} →
    LambdaSSA.Region.Derivation P.Instr L β r → Binary Q β L
  | _, _, _, _, _, .br i h d => br i (Argument.map g ⟨⟨_, h⟩, d⟩)
  | _, _, _, _, _, .let₁ h d b => let₁ (Argument.map g ⟨⟨_, h⟩, d⟩) (relabel g b)
  | _, _, _, _, _, .let₂ h d b => let₂ (Argument.map g ⟨⟨_, h⟩, d⟩) (relabel g b)
  | _, _, _, _, _, .case h d l r => case (Argument.map g ⟨⟨_, h⟩, d⟩) (relabel g l) (relabel g r)
  | _, _, _, _, _, .cfg R e b => cfg R (relabel g e) (fun i => relabel g (b i))

def map (g : P ⟶ Q) (a : Binary P β L) : Binary Q β L := relabel g a.2

end Binary
end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
