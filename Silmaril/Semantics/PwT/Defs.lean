module

public import Silmaril.Semantics.PwT.Formula.Defs

/-!
# Predicate transformers and components of the PwT semantics

Adapted from weakmemory/pwt (`PredTransformer.v`, `Pomset.v`, `Semantics.v`,
MIT, see `NOTICES/PwT`). These operations take the event data as parameters.
They impose no order, consistency or execution constraints by themselves.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

abbrev Transformer := Formula → Formula

/-- Definition 4.2. Preservation is binary and up to semantic equivalence.
Neither preservation of truth nor preservation of falsity is required. -/
structure IsPT (T : Transformer) : Prop where
  disj : ∀ p q, (T (p.disj q)).Equiv ((T p).disj (T q))
  conj : ∀ p q, (T (p.conj q)).Equiv ((T p).conj (T q))
  mono : ∀ {p q}, p.Entails q → (T p).Entails (T q)

/-- Conditional choice, as in I4. -/
def choose (g : Formula) (T U : Transformer) (p : Formula) : Formula :=
  (g.conj (T p)).disj (g.neg.conj (U p))

/-- Conjunction of guarded transformers. A world with no active guard yields truth. -/
def guarded {α : Type} (xs : List α) (g : α → Formula) (T : α → Transformer)
    (p : Formula) : Formula :=
  Formula.conjList (xs.map fun i => (g i).impl (T i p))

/-- R1 allows duplicate occurrences of one index. -/
def Exclusive {α : Type} (xs : List α) (g : α → Formula) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, ((g i).conj (g j)).Satisfiable → i = j

abbrev EventSet := Event → Prop
abbrev Family := EventSet → Transformer

/-- Definition 4.3 and the two corresponding fields of Coq's `wf`. -/
structure IsFamily (E : EventSet) (T : Family) : Prop where
  pt : ∀ D, IsPT (T D)
  mono : ∀ C D, (∀ e, C e → E e → D e) → ∀ p, (T C p).Entails (T D p)

/-- S4 uses the same index in both factors, with the left factor outermost. -/
def seqFamily (T U : Family) : Family := fun D => T D ∘ U D

/-- S5 uses the whole left support. -/
def seqTerm (E : EventSet) (T : Family) (a b : Formula) : Formula :=
  a.conj (T E b)

/-- S3 uses the whole left support for a right read and the strict predecessor
set in the *result* for other labels. A shared event has two alternatives. -/
def seqPre (left right : List Event) (label : Event → Action) (dep : Event → Event → Prop)
    (k₁ k₂ : Event → Formula) (T : Family) (e : Event) : Formula :=
  let D := if (label e).isRead then (· ∈ left) else (fun d => dep d e)
  if e ∈ right then
    (if e ∈ left then k₁ e else Formula.ff).disj (T D (k₂ e))
  else if e ∈ left then k₁ e else Formula.tt

/-- W4 substitutes the location first. The inserted Q replacement is untouched. -/
def writePT (x : Loc) (m : Expr) (enabled : Formula) (p : Formula) : Formula :=
  (p.substLoc x m).substQ x enabled

/-- The two inner implications of R4. Only an independent read admits
`x = s_e` alongside the value recorded in the label. -/
def readCase (r : Reg) (x : Loc) (e : Event) (v : Value) (dependent : Bool)
    (p : Formula) : Formula :=
  let hit := Formula.eqEE (.val v) (.ereg e)
  let allowed := if dependent then hit else hit.disj (.eqLE x (.ereg e))
  ((Formula.q x).impl allowed).impl (p.substReg r (.ereg e))

/-- `read_τ_def` for one fallback register. The READ relation in Coq
requires equivalence to this formula for *every* fallback register. -/
def readPT (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) :
    Formula :=
  let yes := guarded (es.filter (fun e => decide (D e))) g
    (fun e => readCase r x e (v e) true) p
  let no := guarded (es.filter (fun e => !decide (D e))) g
    (fun e => readCase r x e (v e) false) p
  let absent := Formula.conjList (es.map fun e => (g e).neg)
  yes.conj (no.conj (absent.impl (p.substReg r (.reg s))))

end Silmaril.Semantics.PwT
