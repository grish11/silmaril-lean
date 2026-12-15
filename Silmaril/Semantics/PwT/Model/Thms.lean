module

public import Silmaril.Semantics.PwT.Model.Defs
public import Silmaril.Semantics.PwT.Thms
import Silmaril.Proofs.Semantics.PwT.Model

public section

namespace Silmaril.Semantics.PwT

/-! ## Transport between named events and the public pomset -/

theorem core_finite (P : Model) : Finite P.core.E :=
  Proofs.Semantics.PwT.core_finite P

theorem label_on (P : Model) (e : Occurrence P.events) :
    P.label e.val = P.core.label (P.index e) :=
  Proofs.Semantics.PwT.label_on P e

theorem label_outside (P : Model) (e : Event) (h : e ∉ P.events) :
    P.label e = Action.defaultAction :=
  Proofs.Semantics.PwT.label_outside P e h

theorem dep_on (P : Model) (a b : Occurrence P.events) :
    P.dep a.val b.val ↔ P.core.lt (P.index a) (P.index b) :=
  Proofs.Semantics.PwT.dep_on P a b

theorem dep_support (P : Model) {d e : Event} (h : P.dep d e) : d ∈ P.events ∧ e ∈ P.events :=
  Proofs.Semantics.PwT.dep_support P h

theorem dep_irrefl (P : Model) (e : Event) : ¬ P.dep e e :=
  Proofs.Semantics.PwT.dep_irrefl P e

theorem dep_trans (P : Model) {a b c : Event} (ab : P.dep a b) (bc : P.dep b c) :
    P.dep a c :=
  Proofs.Semantics.PwT.dep_trans P ab bc

theorem ofNamed_label (es : List Event) (lbl : Event → Action) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (k : Event → Formula) (T : Family) (t : Formula) (e : Event) :
    (Model.ofNamed es lbl edge irr trans k T t).label e =
      if e ∈ es then lbl e else Action.defaultAction :=
  Proofs.Semantics.PwT.ofNamed_label es lbl edge irr trans k T t e

theorem ofNamed_dep (es : List Event) (lbl : Event → Action) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (k : Event → Formula) (T : Family) (t : Formula) (d e : Event) :
    (Model.ofNamed es lbl edge irr trans k T t).dep d e ↔
      d ∈ es ∧ e ∈ es ∧ edge d e :=
  Proofs.Semantics.PwT.ofNamed_dep es lbl edge irr trans k T t d e

theorem equivalent_refl (P : Model) : P.Equivalent P :=
  Proofs.Semantics.PwT.equivalent_refl P

theorem equivalent_symm {P Q : Model} (h : P.Equivalent Q) : Q.Equivalent P :=
  Proofs.Semantics.PwT.equivalent_symm h

theorem equivalent_trans {P Q R : Model} (h : P.Equivalent Q) (k : Q.Equivalent R) :
    P.Equivalent R :=
  Proofs.Semantics.PwT.equivalent_trans h k

/-- Equivalent models induce a core isomorphism matching the same event names. -/
theorem equivalent_coreIso {P Q : Model} (h : P.Equivalent Q) :
    ∃ i : Pomset.Iso P.core Q.core,
      ∀ (e : Event) (hp : e ∈ P.events) (hq : e ∈ Q.events),
        i.toEquiv (P.index ⟨e, hp⟩) = Q.index ⟨e, hq⟩ :=
  Proofs.Semantics.PwT.equivalent_coreIso h

/-! ## Label consistency -/

theorem mem_loadValues (es : List Event) (lbl : Event → Action) (e : Event) (v : Value) :
    (e, v) ∈ loadValues es lbl ↔ e ∈ es ∧ ∃ b μ x, (lbl e).label = .load b μ x v :=
  Proofs.Semantics.PwT.mem_loadValues es lbl e v

theorem theta_func_list (es : List Event) (lbl : Event → Action) {e : Event} {u v : Value}
    (hu : (e, u) ∈ loadValues es lbl) (hv : (e, v) ∈ loadValues es lbl) : u = v :=
  Proofs.Semantics.PwT.theta_func_list es lbl hu hv

theorem theta_app (es ds : List Event) (lbl : Event → Action) :
    loadValues (es ++ ds) lbl = loadValues es lbl ++ loadValues ds lbl :=
  Proofs.Semantics.PwT.theta_app es ds lbl

theorem theta_lbl_eqdom (es : List Event) (lbl lbl' : Event → Action)
    (eq : ∀ e ∈ es, lbl e = lbl' e) : loadValues es lbl = loadValues es lbl' :=
  Proofs.Semantics.PwT.theta_lbl_eqdom es lbl lbl' eq

theorem theta_map_fst (es : List Event) (lbl : Event → Action) :
    (loadValues es lbl).map Prod.fst = es.filter (fun e => (lbl e).isRead) :=
  Proofs.Semantics.PwT.theta_map_fst es lbl

/-- Coq list difference filters every copy of a name occurring in the second list. -/
theorem theta_list_minus (es ds : List Event) (lbl : Event → Action) :
    loadValues (es.filter fun e => decide (e ∉ ds)) lbl =
      (loadValues es lbl).filter (fun ev => decide (ev ∉ loadValues ds lbl)) :=
  Proofs.Semantics.PwT.theta_list_minus es ds lbl

theorem mem_theta (P : Model) (e : Event) (v : Value) :
    (e, v) ∈ P.theta ↔ e ∈ P.events ∧ ∃ b μ x, (P.label e).label = .load b μ x v :=
  Proofs.Semantics.PwT.mem_theta P e v

theorem theta_functional (P : Model) {e : Event} {u v : Value}
    (hu : (e, u) ∈ P.theta) (hv : (e, v) ∈ P.theta) : u = v :=
  Proofs.Semantics.PwT.theta_functional P hu hv

/-- Right-folded substitution evaluates by updating the world left to right. -/
theorem eval_substERegValList (vs : List (Event × Value)) (p : Formula) (w : World) :
    (p.substERegValList vs).eval w =
      p.eval (vs.foldl (fun a ev => a.setEReg ev.1 ev.2) w) :=
  Proofs.Semantics.PwT.eval_substERegValList vs p w

/-- Def. A.1 and the substitution test in Pomset.v agree even with duplicate IDs. -/
theorem consistent_iff (P : Model) (p : Formula) :
    P.Consistent p ↔ ∃ w, P.Agrees w ∧ p.Holds w :=
  Proofs.Semantics.PwT.consistent_iff P p

/-- Coq label consistency follows from a tautology, with no WF premise. -/
theorem tautology_lconsistent (P : Model) {p : Formula} (taut : p.Tautology) : P.Consistent p :=
  Proofs.Semantics.PwT.tautology_lconsistent P taut

theorem lconsistent_mori (P : Model) {p q : Formula} (h : p.Entails q) :
    P.Consistent p → P.Consistent q :=
  Proofs.Semantics.PwT.lconsistent_mori P h

theorem lconsistent_disj (P : Model) {p q : Formula} (h : P.Consistent p ∨ P.Consistent q) :
    P.Consistent (p.disj q) :=
  Proofs.Semantics.PwT.lconsistent_disj P h

/-- Label agreement constrains event registers, leaving Q free. -/
theorem q_lconsistent (P : Model) (x : Loc) : P.Consistent (.q x) :=
  Proofs.Semantics.PwT.q_lconsistent P x

theorem equivalent_theta {P Q : Model} (h : P.Equivalent Q) (e : Event) (v : Value) :
    (e, v) ∈ P.theta ↔ (e, v) ∈ Q.theta :=
  Proofs.Semantics.PwT.equivalent_theta h e v

theorem consistent_equiv {P Q : Model} (h : P.Equivalent Q) {a b : Formula}
    (eqv : a.Equiv b) : P.Consistent a ↔ Q.Consistent b :=
  Proofs.Semantics.PwT.consistent_equiv h eqv

theorem enabled_equiv {P Q : Model} (h : P.Equivalent Q) : P.enabled.Equiv Q.enabled :=
  Proofs.Semantics.PwT.enabled_equiv h

theorem wf_equiv {P Q : Model} (h : P.Equivalent Q) : P.WF ↔ Q.WF :=
  Proofs.Semantics.PwT.wf_equiv h

/-! ## Extending the label constraints -/

theorem external_list {A : Model} (wf : A.WF) (xs : List (Event × Value))
    (outside : ∀ ev ∈ xs, ev.1 ∉ A.events) (D : EventSet) (p : Formula) :
    ((A.transform D p).substERegValList xs).Equiv (A.transform D (p.substERegValList xs)) :=
  Proofs.Semantics.PwT.external_list wf xs outside D p

/-- Reflection of consistency survives additional load labels on fresh
names. Their substitutions commute through the smaller transformer. -/
theorem reflects_in {A P : Model} (wf : A.WF) (sub : ∀ e ∈ A.events, e ∈ P.events)
    (lbl : ∀ e ∈ A.events, P.label e = A.label e) (D : EventSet) (p : Formula)
    (h : P.Consistent (A.transform D p)) : P.Consistent p :=
  Proofs.Semantics.PwT.reflects_in wf sub lbl D p h

end Silmaril.Semantics.PwT
