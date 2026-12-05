module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! Source interpretation of the pinned Sequences `\o` and `SubSeq`.

Both operators, and the `Len` that `\o` calls, expand from their own parsed
bodies in the pinned Sequences module. No Sequences declaration has a direct
interpretation: only the pinned Naturals stubs are primitives, at their parsed
declaration IDs. The other Sequences declarations are withheld here, so
selecting `Seq`, `Append`, `Head` or `Tail` reports a missing primitive at its
pinned ID, and `SelectSeq`, with its operator argument, an unsupported
primitive signature. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

local macro "resolve_numeric" : tactic => `(tactic|
  simp [signature, Sequences.parsedNumericAt, Sequences.naturalsId, Sequences.revision, List.lookup])

@[expose] public section

/-- Unit indices of `Len`, `s \o t` and `SubSeq` in the pinned Sequences module. -/
def lenUnit : Nat := 2
def concatUnit : Nat := 3
def subSeqUnit : Nat := 7

/-- The caller attests that both trees came from the unedited standard sources
at `Sequences.revision`. The source check script verifies the exact fixture bytes. -/
structure Standards where
  naturals : Surface.Module
  sequences : Surface.Module

/-- A registry resolved with the two standards under their reserved IDs. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

/-- Only the pinned Naturals stubs have primitive interpretations. -/
def signature : ExternalSignature := fun id =>
  (Sequences.parsedNumericAt id).map NumericPrimitive.arity

/-- The Sequences declarations that expand from their pinned bodies. -/
def admitted (id : BindingId) : Bool :=
  [lenUnit, concatUnit, subSeqUnit].any fun unit => id == .declared ⟨Sequences.sequencesId, [.unit unit]⟩


/-! ### Expanded body shapes

The lowering expands each call by substituting the actual terms into the
pinned body, so every occurrence of a formal is its own copy of the actual.
The shapes below name those copies separately. Their sites and binders are the
original body's. -/

abbrev Expr := Term signature .collections

/-- A call of a pinned Naturals stub at its parsed unit. -/
def numeric (unit : Nat) (op : NumericPrimitive)
    (found : Sequences.parsedNumericAt (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) = some op)
    (args : List Expr) : Expr :=
  .external (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) op.arity (by simp [signature, found]) args

def natTerm : Expr := numeric 0 .naturals (by resolve_numeric) []
def plusTerm (a b : Expr) : Expr := numeric 1 .add (by resolve_numeric) [a, b]
def minusTerm (a b : Expr) : Expr := numeric 2 .sub (by resolve_numeric) [a, b]
def leqTerm (a b : Expr) : Expr := numeric 7 .le (by resolve_numeric) [a, b]
def intervalTerm (a b : Expr) : Expr := numeric 11 .interval (by resolve_numeric) [a, b]

/-- `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n` with its choice slot. -/
def lenTerm (slot : Nat) (s : Expr) : Expr :=
  .choose slot (some natTerm) (.eq false (.graphDomain rfl s) (intervalTerm (.numeral 1) (.witness slot)))

def bodySite (unit : Nat) : Site := ⟨Sequences.sequencesId, [.unit unit, .body]⟩

/-- The bound name `i` of the function constructor in a pinned body. -/
def bodyBinder (unit : Nat) : BindingId := .declared ((bodySite unit).child (.bound 0) |>.child (.binder 0))

/-- `s \o t == [i \in 1..(Len(s) + Len(t)) |-> IF i \leq Len(s) THEN s[i] ELSE t[i-Len(s)]]`.
The operand copies appear in source order: `s₁` and `t₁` in the bound, `s₂` in
the guard, `s₃` and `t₂` in the branches, and `s₄` in the subtraction. The
four `Len` choices and the key use the given slots. -/
def concatTerm (key a b c d : Nat) (s₁ t₁ s₂ s₃ t₂ s₄ : Expr) : Expr :=
  .function rfl (bodySite concatUnit) (bodyBinder concatUnit) key
    (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁)))
    (.ite (leqTerm (.witness key) (lenTerm c s₂)) (.index rfl s₃ (.witness key))
      (.index rfl t₂ (minusTerm (.witness key) (lenTerm d s₄))))

/-- `SubSeq(s, m, n) == [i \in 1..(1+n-m) |-> s[i+m-1]]`, parsed as
`1 + (n - m)` and `i + (m - 1)`. `m₁` is the bound's copy of `m` and `m₂` the index's. -/
def subSeqTerm (key : Nat) (s m₁ n m₂ : Expr) : Expr :=
  .function rfl (bodySite subSeqUnit) (bodyBinder subSeqUnit) key
    (intervalTerm (.numeral 1) (plusTerm (.numeral 1) (minusTerm n m₁)))
    (.index rfl s (plusTerm (.witness key) (minusTerm m₂ (.numeral 1))))

end

public def resolve (standards : Standards) (inputs : Registry) (root : ModuleId) :
    Except Resolution.Diagnostic Checked := do
  let registry ← resolveWith .namedFunctionInstanceSyntax
    ((Sequences.naturalsId, .parsed standards.naturals []) ::
      (Sequences.sequencesId, .parsed standards.sequences [("Naturals", Sequences.naturalsId)]) ::
      inputs) root
  return ⟨registry⟩

private def bindPrimitive (id : BindingId) : Bool :=
  if let .declared site := id then
    -- Parsed Naturals bodies are tool stubs, and the unadmitted Sequences
    -- declarations are outside this slice. Neither expands.
    site.moduleId == Sequences.naturalsId ||
      (site.moduleId == Sequences.sequencesId && !admitted id)
  else false

/-- Select a closed state expression with the ordinary collection lowering.
`Len`, `\o` and `SubSeq` expand from their pinned bodies. The other Sequences
declarations and the unadmitted Naturals stubs fail at their pinned IDs.

A qualified call such as `Q!SubSeq(s, m, n)` or `Q!\o(s, t)` goes through the
checked INSTANCE replay: the resolved member names its home declaration, the
instance's substitutions are prepared in the caller's frame, and the home
body expands with the same admission and primitive tests as an unqualified
call. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { parsedPrimitive := bindPrimitive } (allowInstances := true)

private noncomputable def interpret (policy : Policy.{u}) (arity : Nat) :
    (op : Option NumericPrimitive) → op.map NumericPrimitive.arity = some arity →
      Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some op, admitted => (Option.some.inj admitted) ▸ policy.primitive op

/-- The pinned Naturals stubs, interpreted by the tagged numeric primitives. -/
public noncomputable def external (policy : Policy.{u}) :
    ExternalInterpretation Value.{u} signature :=
  fun id arity => interpret policy arity (Sequences.parsedNumericAt id)

/-- Evaluate a lowered term with the tagged collection and Boolean adapters. -/
@[expose] public noncomputable def eval (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (term : Expr) (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy) valuation w

/-- The term has the value under every witness assignment. -/
@[expose] public def Denotes (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (term : Expr) (value : Value.{u}) : Prop :=
  ∀ w, eval policy collection valuation term w = value

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices
