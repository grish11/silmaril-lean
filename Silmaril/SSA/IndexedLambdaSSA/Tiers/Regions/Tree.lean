module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Equations

/-!
# Interpreting operands of a typed λSSA control tree

An operation algebra can identify different LetCase operands. This
structural test retains all jumps, binders and CFGs as written.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Theory (TypingIndex)
open Isotope.SSA.FiniteSum (append)

variable {τ ε : Type} [TypeFormers τ] {P : InstrSig τ ε}
  {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A B : τ}

/-- Keep the control constructors. Replace each operand by a value in the
algebra at the operand's precise typing index. -/
inductive Tree (X : TypingIndex τ → Type) : {n k : Nat} → BoundCtx τ n → (Fin k → τ) → Type
  | br {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} (i : Fin k) :
      X ⟨n, β, L i⟩ → Tree X β L
  | let₁ {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A : τ} :
      X ⟨n, β, A⟩ → Tree X (.snoc β A) L → Tree X β L
  | let₂ {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A B : τ} :
      X ⟨n, β, product A B⟩ → Tree X (.snoc (.snoc β A) B) L → Tree X β L
  | case {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A B : τ} :
      X ⟨n, β, coprod A B⟩ → Tree X (.snoc β A) L → Tree X (.snoc β B) L → Tree X β L
  | cfg {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {c : Nat} (R : Fin c → τ) :
      Tree X β (append R L) →
      ((i : Fin c) → Tree X (.snoc β (R i)) (append R L)) → Tree X β L

def Tree.map {X Y : TypingIndex τ → Type} (f : ∀ {i}, X i → Y i) :
    {n k : Nat} → {β : BoundCtx τ n} → {L : Fin k → τ} → Tree X β L → Tree Y β L
  | _, _, _, _, .br i a => .br i (f a)
  | _, _, _, _, .let₁ a b => .let₁ (f a) (b.map f)
  | _, _, _, _, .let₂ a b => .let₂ (f a) (b.map f)
  | _, _, _, _, .case a l r => .case (f a) (l.map f) (r.map f)
  | _, _, _, _, .cfg R e b => .cfg R (e.map f) (fun i => (b i).map f)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- All LetCase operation algebras in the empty free context. -/
abbrev Model (P : InstrSig τ ε) :=
  Silmaril.Logic.Metatheory.TheoryModel.Algebra.{0,0,0} (LetCase.LocallyNameless.Models.signature P.Instr Γ₀)

abbrev initial (P : InstrSig τ ε) : Model P := LetCase.LocallyNameless.Models.syntaxAlgebra P.Instr Γ₀

def operand (M : Model P) (x : Argument P β A) : M.Carrier ⟨n, β, A⟩ :=
  ((LetCase.LocallyNameless.Models.syntaxIsInitial P.Instr Γ₀).to M).map (Argument.positional P β A x)

def interpret (M : Model P) :
    {n k : Nat} → {β : BoundCtx τ n} → {L : Fin k → τ} → {r : LambdaSSA.Region P.Instr} →
    LambdaSSA.Region.Derivation P.Instr L β r → Tree M.Carrier β L
  | _, _, _, _, _, .br i h d => .br i (operand M ⟨⟨_, h⟩, d⟩)
  | _, _, _, _, _, .let₁ h d b => .let₁ (operand M ⟨⟨_, h⟩, d⟩) (interpret M b)
  | _, _, _, _, _, .let₂ h d b => .let₂ (operand M ⟨⟨_, h⟩, d⟩) (interpret M b)
  | _, _, _, _, _, .case h d l r => .case (operand M ⟨⟨_, h⟩, d⟩) (interpret M l) (interpret M r)
  | _, _, _, _, _, .cfg R e b => .cfg R (interpret M e) (fun i => interpret M (b i))

def observe (M : Model P) (a : Binary P β L) := interpret M a.2

/-- In the syntax algebra the operand values contain the original positional derivations. -/
def read : {n k : Nat} → {β : BoundCtx τ n} → {L : Fin k → τ} → Tree (initial P).Carrier β L → Binary P β L
  | _, _, _, _, .br i a => Binary.br i ((Argument.positional P _ _).symm a)
  | _, _, _, _, .let₁ a b => Binary.let₁ ((Argument.positional P _ _).symm a) (read b)
  | _, _, _, _, .let₂ a b => Binary.let₂ ((Argument.positional P _ _).symm a) (read b)
  | _, _, _, _, .case a l r => Binary.case ((Argument.positional P _ _).symm a) (read l) (read r)
  | _, _, _, _, .cfg R e b => Binary.cfg R (read e) (fun i => read (b i))

abbrev reduct {Q : InstrSig τ ε} (g : P ⟶ Q) : Model Q ⥤ Model P :=
  ((Isotope.Institution.LetCase.inst Γ₀).map g).mod

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural
