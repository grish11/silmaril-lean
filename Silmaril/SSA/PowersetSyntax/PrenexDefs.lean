module

public import Silmaril.SSA.PowersetSyntax.Thms

/-!
# One common list of existential parameters

A stronger reading of the instruction conclusion in S6 of Neel
Krishnaswami's `notes/lab-assertions-powerset.md` §7.1. This requires
all disjuncts to use the same telescope. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {Γ : Ctx S} {L : S.LTy}

/-- A finite disjunction of unquantified instances. The formulas in
the instances (including their frames) may still have quantifiers. -/
inductive Choices (H : Relation D Γ L .reg) {Δ} (ρ : Names D Γ Δ) (Q : Label D Δ L) :
    Form D Δ → Prop
  | empty : Choices H ρ Q .bot
  | one {U} : H Δ ρ U Q → Choices H ρ Q U
  | join {U V} : Choices H ρ Q U → Choices H ρ Q V → Choices H ρ Q (U.join V)

/-- Existentials, possibly none, outside the entire disjunction. -/
inductive Prenex (H : Relation D Γ L .reg) :
    ∀ Δ, Names D Γ Δ → Form D Δ → Label D Δ L → Prop
  | choices {Δ ρ Q U} : Choices H ρ Q U → Prenex H Δ ρ U Q
  | bind {Δ a ρ Q U} :
      Prenex H (a :: Δ) ρ.up U (Label.up Q) → Prenex H Δ ρ U.ex Q

namespace PrenexExample

/-- Extend any ambient signature by two unit instructions. The
construction does not depend on the other contracts. -/
structure Base where
  old : Sig
  loc : old.Ty
  val : old.Ty

inductive Action | start | check

abbrev Base.sig (B : Base) : Sig :=
  { B.old with
    EOp := B.old.EOp ⊕ Action
    esrc := Sum.elim B.old.esrc (fun _ => .unit)
    etrg := Sum.elim B.old.etrg (fun _ => .unit) }

inductive Extra | param | ghost

inductive Symbol (B : Base) : List (B.sig.Ty ⊕ Extra) → (B.sig.Ty ⊕ Extra) → Type
  | first : Symbol B [] (.inr .ghost)
  | fromParam : Symbol B [.inr .param] (.inr .ghost)

inductive Predicate (B : Base) : List (B.sig.Ty ⊕ Extra) → Type
  | entry : Predicate B [.inr .ghost]
  | exit : Predicate B [.inr .ghost]

abbrev Base.lang (B : Base) : Language B.sig :=
  ⟨Extra, B.loc, B.val, Symbol B, Predicate B⟩

variable {B : Base} {Δ : List B.lang.Kind}

def first : Expr B.lang Δ (.inr .ghost) := .call .first (fun x => nomatch x)

def fromParam (t : Expr B.lang Δ (.inr .param)) : Expr B.lang Δ (.inr .ghost) :=
  .call .fromParam (Sub.cons t Sub.nil)

def mark (p : Predicate B [.inr .ghost]) (e : Expr B.lang Δ (.inr .ghost)) : Form B.lang Δ :=
  .atom p (Sub.cons e Sub.nil)

/-- The second disjunct binds a parameter of a sort with no closed term. -/
def allowed (p : Predicate B [.inr .ghost]) : Form B.lang Δ :=
  (mark p first).join (mark p (fromParam (.var .here))).ex

abbrev Existing (B : Base) := (f : B.old.EOp) → Contract B.lang (.inl f)

def contracts (E : Existing B) : Contracts B.lang
  | .inl f => E f
  | .inr .start =>
    { ghost := .inr .ghost
      pre := mark .entry (.var .here)
      post := mark .exit (.var (.next .here)) }
  | .inr .check =>
    { ghost := .inr .ghost
      pre := allowed .exit
      post := .emp }

def suffix (B : Base) : Reg B.sig [.unit] (.arr .unit) :=
  .op (.inr .check) .unit (.app .stoup .unit)

def code (B : Base) : Reg B.sig [] (.arr .unit) :=
  .op (.inr .start) .unit (suffix B)

def names (B : Base) : Names B.lang [] [] := ⟨fun x => nomatch x⟩

/-- Allow even unnormalized proofs for the continuation. -/
def step (E : Existing B) : Relation B.lang [] (.arr .unit) .reg :=
  OpStep (contracts E (.inr .start)) .unit (Typing (bare B.lang) (contracts E) (suffix B))

end PrenexExample
end Silmaril.SSA.PowersetSyntax
