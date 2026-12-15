module

public import Silmaril.Semantics.PwT.Denotation.Defs
public import Silmaril.Semantics.PwT.Model.Thms
public import Silmaril.Semantics.PwT.Substitution.Thms
import Silmaril.Proofs.Semantics.PwT.Denotation

public section

namespace Silmaril.Semantics.PwT

/-! ## Valuation updates -/

theorem eval_noERegs (p : Formula) (h : p.usedERegs = []) (w : World) (e : Event) (v : Value) :
    p.eval (w.setEReg e v) = p.eval w :=
  Proofs.Semantics.PwT.eval_noERegs p h w e v

/-- A deterministic update sufficient for all the logical fields of wf.
It must preserve read-label agreement and commute with external updates. -/
theorem wf_update (P : Model) (f : World → World)
    (run : ∀ D p w, (P.transform D p).Holds w ↔ p.Holds (f w))
    (agree : ∀ w, P.Agrees w → P.Agrees (f w))
    (commute : ∀ e ∉ P.events, ∀ v w, f (w.setEReg e v) = (f w).setEReg e v)
    (outside : ∀ e ∉ P.events, (P.pre e).Equiv .tt) : P.WF :=
  Proofs.Semantics.PwT.wf_update P f run agree commute outside

theorem skip_wf {P : Model} (h : Skip P) : P.WF :=
  Proofs.Semantics.PwT.skip_wf h

theorem fence_wf {P : Model} {α : ThreadId} {μ : Mode} (h : Fence P α μ) : P.WF :=
  Proofs.Semantics.PwT.fence_wf h

theorem assign_wf {P : Model} {r : Reg} {m : Expr} (h : Assign P r m) : P.WF :=
  Proofs.Semantics.PwT.assign_wf h

theorem write_wf {P : Model} {α : ThreadId} {x : Loc} {m : Expr} {μ : Mode} {v : Event → Value}
    (h : Write P α x m μ v) : P.WF :=
  Proofs.Semantics.PwT.write_wf h

/-! ## Read -/

/-- A common transformer for every fallback forces guard coverage. A
fresh ordinary register can vary independently of the finite guard list. -/
theorem readPT_cover (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (S : Transformer)
    (h : ∀ s p, (S p).Equiv (readPT es r x v g D s p)) :
    (Formula.disjList (es.map g)).Tautology :=
  Proofs.Semantics.PwT.readPT_cover es r x v g D S h

/-- R4 forces existence and R1 forces uniqueness by name, even with repeats. -/
theorem read_unique {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g) (w : World) :
    ∃! e, e ∈ P.events ∧ (g e).Holds w :=
  Proofs.Semantics.PwT.read_unique rd w

/-- Changing the enumeration, including multiplicities, preserves R4.
Coq's `read_τ_def_more` obtains this hypothesis from model equivalence. -/
theorem read_τ_def_more {es ds : List Event} (same : ∀ e, e ∈ es ↔ e ∈ ds)
    (r : Reg) (x : Loc) (v : Event → Value) (g : Event → Formula)
    (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) :
    (readPT es r x v g D s p).Equiv (readPT ds r x v g D s p) :=
  Proofs.Semantics.PwT.read_τ_def_more same r x v g D s p

/-- Bind every alternative to its labelled value. Additional bindings are
allowed. The bound interpretation is independent of the index. -/
theorem holds_bound_readPT (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (xs : List (Event × Value)) (fn : Functional xs)
    (hit : ∀ e ∈ es, (e, v e) ∈ xs)
    (fresh : ∀ e ∈ es, ∀ f ∈ (g e).usedERegs, f ∉ xs.map Prod.fst)
    (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) (w : World) :
    ((readPT es r x v g D s p).substERegValList xs).Holds w ↔
      (∀ e ∈ es, (g e).Holds w → ((p.substERegValList xs).substReg r (.val (v e))).Holds w) ∧
      ((∀ e ∈ es, ¬ (g e).Holds w) → ((p.substERegValList xs).substReg r (.reg s)).Holds w) :=
  Proofs.Semantics.PwT.holds_bound_readPT es r x v g xs fn hit fresh D s p w

/-- For a Coq READ at θ, only the selected alternative matters.
The original postcondition receives the full label substitution. -/
theorem read_bound {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (D : EventSet) (p : Formula) (w : World) :
    ((P.transform D p).substERegValList P.theta).Holds w ↔
      ∃ e ∈ P.events, (g e).Holds w ∧ ((p.substERegValList P.theta).substReg r (.val (v e))).Holds w :=
  Proofs.Semantics.PwT.read_bound rd D p w

theorem holds_readCase (r : Reg) (x : Loc) (e : Event) (v : Value) (dep : Bool)
    (p : Formula) (w : World) :
    (readCase r x e v dep p).Holds w ↔
      ((w.q x → v = w.ereg e ∨ (dep = false ∧ w.loc x = w.ereg e)) →
        p.Holds (w.setReg r (w.ereg e))) :=
  Proofs.Semantics.PwT.holds_readCase r x e v dep p w

theorem read_nonempty {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) : P.events ≠ [] :=
  Proofs.Semantics.PwT.read_nonempty h

/-- Even acquiring reads have tautological termination under Coq R4 and R5. -/
theorem read_terminates {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) :
    P.termination.Tautology :=
  Proofs.Semantics.PwT.read_terminates h

theorem read_wf {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) : P.WF :=
  Proofs.Semantics.PwT.read_wf h

/-! ## Statement judgments -/

theorem dep_union {P A B : Model} (h : Union P A B) {d e : Event}
    (edge : A.dep d e ∨ B.dep d e) : P.dep d e :=
  Proofs.Semantics.PwT.dep_union h edge

theorem skip_init : Skip Model.init :=
  Proofs.Semantics.PwT.skip_init

theorem init_wf : Model.init.WF :=
  Proofs.Semantics.PwT.init_wf

/-- Semantics.v, semantics_wf. No global syntactic restriction on the statement. -/
theorem denotes_wf {α : ThreadId} {s : Stmt} {P : Model} (h : Denotes α s P) : P.WF :=
  Proofs.Semantics.PwT.denotes_wf h

/-- Q is unconstrained in the outer world. A bare read cannot by itself
satisfy Coq's completeness criterion. -/
theorem read_incomplete {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) : ¬ P.Complete :=
  Proofs.Semantics.PwT.read_incomplete h

/-! ## Congruence of the sequential rule (Semantics.v) -/

theorem pomset_union_more {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') : Union P A B ↔ Union P' A' B' :=
  Proofs.Semantics.PwT.pomset_union_more p a b

theorem label_union_more {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') :
    LabelUnion P A B ↔ LabelUnion P' A' B' :=
  Proofs.Semantics.PwT.label_union_more p a b

/-- Coq's I3 respects both operand equivalences, including changes to multiplicity. -/
theorem if_κ_def_more {A A' B B' : Model} (a : A.Equivalent A') (b : B.Equivalent B')
    (g : Formula) (e : Event) : (ifPre A B g e).Equiv (ifPre A' B' g e) :=
  Proofs.Semantics.PwT.if_κ_def_more a b g e

/-- Coq's IFF respects equivalence in the result and both arms. -/
theorem if_more {P P' A A' B B' : Model} (p : P.Equivalent P') (a : A.Equivalent A')
    (b : B.Equivalent B') (g : Formula) : Branch P A B g ↔ Branch P' A' B' g :=
  Proofs.Semantics.PwT.if_more p a b g

/-- Coq's `seq_κ_def_more`. Only the left transformer needs lawfulness. -/
theorem seq_κ_def_more {A A' B B' : Model} {r r' : Event → Event → Prop} {f f' : Event → Action}
    (wf : A.WF) (a : A.Equivalent A') (b : B.Equivalent B')
    (edge : ∀ d e, r d e ↔ r' d e) (lbl : ∀ e, f e = f' e) (e : Event) :
    (seqPre A.events B.events f r A.pre B.pre A.transform e).Equiv
      (seqPre A'.events B'.events f' r' A'.pre B'.pre A'.transform e) :=
  Proofs.Semantics.PwT.seq_κ_def_more wf a b edge lbl e

/-- The relational rule is invariant under equivalence in all three arguments. -/
theorem seq_more {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') : Seq P A B ↔ Seq P' A' B' :=
  Proofs.Semantics.PwT.seq_more p a b

/-! ## Changing the representative of the result -/

/-- Coq's READ morphism keeps the values and guards fixed. -/
theorem read_more {P Q : Model} (eq : P.Equivalent Q) (α : ThreadId) (r : Reg)
    (μ : Mode) (x : Loc) (v : Event → Value) (g : Event → Formula) :
    Read P α r μ x v g ↔ Read Q α r μ x v g :=
  Proofs.Semantics.PwT.read_more eq α r μ x v g

/-- Coq's SKIP morphism keeps the empty effect up to model equivalence. -/
theorem skip_more {P Q : Model} (eq : P.Equivalent Q) : Skip P ↔ Skip Q :=
  Proofs.Semantics.PwT.skip_more eq

/-- With fixed expression, values and name, membership alone determines W3. -/
theorem write_κ_def_more {P Q : Model} (eq : P.Equivalent Q) (m : Expr)
    (v : Event → Value) (e : Event) : (writePre P m v e).Equiv (writePre Q m v e) :=
  Proofs.Semantics.PwT.write_κ_def_more eq m v e

/-- Transport WRITE with the same label values, including nonminimal preconditions. -/
theorem write_more {P Q : Model} (eq : P.Equivalent Q) (α : ThreadId) (x : Loc)
    (m : Expr) (μ : Mode) (v : Event → Value) :
    Write P α x m μ v ↔ Write Q α x m μ v :=
  Proofs.Semantics.PwT.write_more eq α x m μ v

theorem denotes_equiv {P Q : Model} (eq : P.Equivalent Q) (α : ThreadId) (s : Stmt) :
    Denotes α s P ↔ Denotes α s Q :=
  Proofs.Semantics.PwT.denotes_equiv eq α s

/-! ## Skip identities -/

theorem seq_init_right {P : Model} (wf : P.WF) : Seq P P Model.init :=
  Proofs.Semantics.PwT.seq_init_right wf

theorem seq_init_left {P : Model} (wf : P.WF) : Seq P Model.init P :=
  Proofs.Semantics.PwT.seq_init_left wf

/-- Any representative of skip on the right gives an equivalent result. -/
theorem seq_skip_equiv_right {P A B : Model} (h : Seq P A B) (skip : Skip B) :
    P.Equivalent A :=
  Proofs.Semantics.PwT.seq_skip_equiv_right h skip

theorem seq_skip_equiv_left {P A B : Model} (h : Seq P A B) (skip : Skip A) (wf : B.WF) :
    P.Equivalent B :=
  Proofs.Semantics.PwT.seq_skip_equiv_left h skip wf

/-- Draft Lemma 4.5a for the Coq profile. Both directions keep P fixed. -/
theorem skip_seq_id_right (α : ThreadId) (s : Stmt) (P : Model) :
    Denotes α (.seq s .skip) P ↔ Denotes α s P :=
  Proofs.Semantics.PwT.skip_seq_id_right α s P

theorem skip_seq_id_left (α : ThreadId) (s : Stmt) (P : Model) :
    Denotes α (.seq .skip s) P ↔ Denotes α s P :=
  Proofs.Semantics.PwT.skip_seq_id_left α s P

end Silmaril.Semantics.PwT
