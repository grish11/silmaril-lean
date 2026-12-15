module

public import Silmaril.Semantics.PwT.Language.Defs
public import Silmaril.Semantics.PwT.Model.Defs

/-!
# Statement semantics for named pomsets with transformers

Adapted from weakmemory/pwt, Semantics.v (MIT, see `NOTICES/PwT`).
The result model is always the first model argument. Each relation constrains
a proposed result. It does not generate a schedule or a reads-from witness.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- Union of names with exact restriction of the result order to each side. -/
structure Union (P A B : Model) : Prop where
  events : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events
  left : ∀ d e, (d ∈ A.events ∧ e ∈ A.events ∧ P.dep d e) ↔ A.dep d e
  right : ∀ d e, (d ∈ B.events ∧ e ∈ B.events ∧ P.dep d e) ↔ B.dep d e

structure LabelUnion (P A B : Model) : Prop where
  left : ∀ e ∈ A.events, P.label e = A.label e
  right : ∀ e ∈ B.events, P.label e = B.label e

/-- Empty support forces empty order and the default label everywhere. -/
structure EmptyEffect (P : Model) (T : Transformer) : Prop where
  events : P.events = []
  transform : ∀ D p, (P.transform D p).Equiv (T p)
  termination : P.termination.Equiv .tt
  pre : ∀ e, (P.pre e).Equiv .tt

abbrev Skip (P : Model) := EmptyEffect P id

structure Assign (P : Model) (r : Reg) (m : Expr) : Prop where
  effect : EmptyEffect P (Formula.substReg r m)
  noERegs : m.usedERegs = []

def AtMostOne (P : Model) : Prop := ∀ e ∈ P.events, ∀ d ∈ P.events, e = d

structure Fence (P : Model) (α : ThreadId) (μ : Mode) : Prop where
  events : AtMostOne P
  label : ∀ e ∈ P.events, P.label e = ⟨.fence μ, α⟩
  pre : ∀ e, (P.pre e).Equiv .tt
  transform : ∀ D p, (P.transform D p).Equiv p
  termination : P.termination.Equiv (if P.events = [] then .ff else .tt)
  dep : ∀ d e, ¬ P.dep d e

def readPre (P : Model) (x : Loc) (e : Event) : Formula :=
  if e ∈ P.events then .q x else .tt

/-- R4 quantifies over every fallback register. R5 uses a conjunction,
exactly as in Coq. The enabling guards and preconditions are separate. -/
structure Read (P : Model) (α : ThreadId) (r : Reg) (μ : Mode) (x : Loc)
    (v : Event → Value) (g : Event → Formula) : Prop where
  exclusive : Exclusive P.events g
  label : ∀ e ∈ P.events, P.label e = ⟨.load false μ x (v e), α⟩
  pre : ∀ e, (P.pre e).Entails (readPre P x e)
  outside : ∀ e ∉ P.events, (P.pre e).Equiv .tt
  transform : ∀ D [DecidablePred D] p s, (P.transform D p).Equiv (readPT P.events r x v g D s p)
  termination : P.termination.Equiv
    (if Mode.acquire.le μ ∧ P.events = [] then P.enabled else .tt)
  dep : ∀ d e, ¬ P.dep d e
  noERegs : ∀ e, (g e).usedERegs = []

def writePre (P : Model) (m : Expr) (v : Event → Value) (e : Event) : Formula :=
  if e ∈ P.events then .eqEE m (.val (v e)) else .tt

structure Write (P : Model) (α : ThreadId) (x : Loc) (m : Expr) (μ : Mode)
    (v : Event → Value) : Prop where
  exclusive : Exclusive P.events P.pre
  label : ∀ e ∈ P.events, P.label e = ⟨.store .plain μ x (v e), α⟩
  pre : ∀ e, (P.pre e).Entails (writePre P m v e)
  outside : ∀ e ∉ P.events, (P.pre e).Equiv .tt
  invariant : ∀ e d u, ((P.pre e).substERegVal d u).Equiv (P.pre e)
  transform : ∀ D p, (P.transform D p).Equiv (writePT x m P.enabled p)
  termination : P.termination.Equiv P.enabled
  dep : ∀ d e, ¬ P.dep d e
  noERegs : m.usedERegs = []
  possible : ∀ e ∈ P.events, (Formula.eqEE m (.val (v e))).Satisfiable

/-- P4 retains only the right transform. -/
structure Par (P A B : Model) : Prop where
  union : Union P A B
  disjoint : ∀ e ∈ A.events, e ∉ B.events
  labels : LabelUnion P A B
  pre : ∀ e, (P.pre e).Equiv (if e ∈ A.events then A.pre e else B.pre e)
  transform : ∀ D p, (P.transform D p).Equiv (B.transform D p)
  termination : P.termination.Equiv (A.termination.conj B.termination)
  wf : P.WF
  wfLeft : A.WF

/-- Shared events are allowed. The result order chooses the S3 index. -/
structure Seq (P A B : Model) : Prop where
  union : Union P A B
  labels : LabelUnion P A B
  pre : ∀ e, (P.pre e).Equiv (seqPre A.events B.events P.label P.dep A.pre B.pre A.transform e)
  transform : ∀ D p, (P.transform D p).Equiv (seqFamily A.transform B.transform D p)
  termination : P.termination.Equiv (seqTerm A.support A.transform A.termination B.termination)
  wf : P.WF
  wfLeft : A.WF

def ifPre (A B : Model) (g : Formula) (e : Event) : Formula :=
  if e ∈ B.events then
    if e ∈ A.events then (g.conj (A.pre e)).disj (g.neg.conj (B.pre e))
    else g.neg.conj (B.pre e)
  else if e ∈ A.events then g.conj (A.pre e) else .tt

structure Branch (P A B : Model) (g : Formula) : Prop where
  union : Union P A B
  labels : LabelUnion P A B
  pre : ∀ e, (P.pre e).Equiv (ifPre A B g e)
  transform : ∀ D p, (P.transform D p).Equiv (choose g (A.transform D) (B.transform D) p)
  termination : P.termination.Equiv ((g.conj A.termination).disj (g.neg.conj B.termination))
  wf : P.WF

/-- Coq interprets both parallel substatements at the same thread ID.
Only assignment and write require their expression to omit event registers. -/
inductive Denotes (α : ThreadId) : Stmt → Model → Prop where
  | skip {P} : Skip P → Denotes α .skip P
  | assign {P r m} : Assign P r m → Denotes α (.assign r m) P
  | read {P r μ x v g} : Read P α r μ x v g → Denotes α (.read r x μ) P
  | write {P x m μ v} : Write P α x m μ v → Denotes α (.write x μ m) P
  | fence {P μ} : Fence P α μ → Denotes α (.fence μ) P
  | par {P A B a b} : Denotes α a A → Denotes α b B → Par P A B → Denotes α (.par a b) P
  | seq {P A B a b} : Denotes α a A → Denotes α b B → Seq P A B → Denotes α (.seq a b) P
  | ite {P A B m a b} : Denotes α a A → Denotes α b B → Branch P A B (.neg (.eqEE m (.val 0))) →
      Denotes α (.ite m a b) P

def seqExtend (α : ThreadId) (left : Model → Prop) (s : Stmt) (P : Model) : Prop :=
  ∃ B, Denotes α s B ∧ ∃ A, left A ∧ Seq P A B

end Silmaril.Semantics.PwT
