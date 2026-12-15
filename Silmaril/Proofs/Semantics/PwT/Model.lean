module

public import Silmaril.Semantics.PwT.Model.Defs
public import Silmaril.Semantics.PwT.Thms
import Mathlib.Data.Set.Finite.Basic

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Transport between named events and the public pomset -/

theorem core_finite (P : Model) : Finite P.core.E := by
  have : Finite (Occurrence P.events) := P.events.finite_toSet.to_subtype
  exact Finite.of_equiv _ P.index

theorem label_on (P : Model) (e : Occurrence P.events) :
    P.label e.val = P.core.label (P.index e) := by
  simp [Model.label, e.property]

theorem label_outside (P : Model) (e : Event) (h : e ∉ P.events) :
    P.label e = Action.defaultAction := by
  simp [Model.label, h]

theorem dep_on (P : Model) (a b : Occurrence P.events) :
    P.dep a.val b.val ↔ P.core.lt (P.index a) (P.index b) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨a.property, b.property, h⟩⟩

theorem dep_support (P : Model) {d e : Event} (h : P.dep d e) : d ∈ P.events ∧ e ∈ P.events :=
  by obtain ⟨hd, he, _⟩ := h; exact ⟨hd, he⟩

theorem dep_irrefl (P : Model) (e : Event) : ¬ P.dep e e :=
  fun ⟨_, _, h⟩ => P.core.lt_irrefl _ h

theorem dep_trans (P : Model) {a b c : Event} (ab : P.dep a b) (bc : P.dep b c) :
    P.dep a c := by
  obtain ⟨ha, _, h₁⟩ := ab
  obtain ⟨_, hc, h₂⟩ := bc
  exact ⟨ha, hc, P.core.lt_trans h₁ h₂⟩

theorem ofNamed_label (es : List Event) (lbl : Event → Action) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (k : Event → Formula) (T : Family) (t : Formula) (e : Event) :
    (Model.ofNamed es lbl edge irr trans k T t).label e =
      if e ∈ es then lbl e else Action.defaultAction := by
  by_cases he : e ∈ es <;> simp [Model.label, Model.ofNamed, he]
  rfl

theorem ofNamed_dep (es : List Event) (lbl : Event → Action) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (k : Event → Formula) (T : Family) (t : Formula) (d e : Event) :
    (Model.ofNamed es lbl edge irr trans k T t).dep d e ↔
      d ∈ es ∧ e ∈ es ∧ edge d e :=
  ⟨fun ⟨hd, he, h⟩ => ⟨hd, he, h⟩, fun ⟨hd, he, h⟩ => ⟨hd, he, h⟩⟩

theorem equivalent_refl (P : Model) : P.Equivalent P :=
  ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem equivalent_symm {P Q : Model} (h : P.Equivalent Q) : Q.Equivalent P :=
  ⟨fun e => (h.events e).symm, fun e => (h.label e).symm, fun e w => (h.pre e w).symm,
    fun D p w => (h.transform D p w).symm, fun w => (h.termination w).symm,
    fun d e => (h.dep d e).symm⟩

theorem equivalent_trans {P Q R : Model} (h : P.Equivalent Q) (k : Q.Equivalent R) :
    P.Equivalent R :=
  ⟨fun e => (h.events e).trans (k.events e), fun e => (h.label e).trans (k.label e),
    fun e w => (h.pre e w).trans (k.pre e w),
    fun D p w => (h.transform D p w).trans (k.transform D p w),
    fun w => (h.termination w).trans (k.termination w),
    fun d e => (h.dep d e).trans (k.dep d e)⟩

/-- Equivalent models induce a core isomorphism matching the same event names. -/
theorem equivalent_coreIso {P Q : Model} (h : P.Equivalent Q) :
    ∃ i : Pomset.Iso P.core Q.core,
      ∀ (e : Event) (hp : e ∈ P.events) (hq : e ∈ Q.events),
        i.toEquiv (P.index ⟨e, hp⟩) = Q.index ⟨e, hq⟩ := by
  let f := Equiv.subtypeEquivRight h.events
  let g := P.index.symm.trans (f.trans Q.index)
  have atName (e : Occurrence P.events) : g (P.index e) = Q.index (f e) := by simp [g]
  refine ⟨⟨g, ?_, ?_⟩, fun e hp _ => atName ⟨e, hp⟩⟩
  · rintro a b
    obtain ⟨d, rfl⟩ := P.index.surjective a
    obtain ⟨e, rfl⟩ := P.index.surjective b
    rw [atName, atName, ← dep_on, ← dep_on]
    exact (h.dep d.val e.val).symm
  · intro a
    obtain ⟨e, rfl⟩ := P.index.surjective a
    rw [atName, ← label_on, ← label_on]
    exact (h.label e.val).symm

/-! ## Label consistency -/

theorem mem_loadValues (es : List Event) (lbl : Event → Action) (e : Event) (v : Value) :
    (e, v) ∈ loadValues es lbl ↔ e ∈ es ∧ ∃ b μ x, (lbl e).label = .load b μ x v := by
  unfold loadValues
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, he⟩
    cases hl : (lbl d).label <;> simp [hl] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hd, _, _, _, hl⟩
  · rintro ⟨he, b, μ, x, hl⟩
    exact ⟨e, he, by simp [hl]⟩

theorem theta_func_list (es : List Event) (lbl : Event → Action) {e : Event} {u v : Value}
    (hu : (e, u) ∈ loadValues es lbl) (hv : (e, v) ∈ loadValues es lbl) : u = v := by
  obtain ⟨_, _, _, _, a⟩ := (mem_loadValues _ _ _ _).mp hu
  obtain ⟨_, _, _, _, b⟩ := (mem_loadValues _ _ _ _).mp hv
  cases a.symm.trans b
  rfl

theorem theta_app (es ds : List Event) (lbl : Event → Action) :
    loadValues (es ++ ds) lbl = loadValues es lbl ++ loadValues ds lbl := by
  simp [loadValues]

theorem theta_lbl_eqdom (es : List Event) (lbl lbl' : Event → Action)
    (eq : ∀ e ∈ es, lbl e = lbl' e) : loadValues es lbl = loadValues es lbl' := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change loadValues ([e] ++ es) lbl = loadValues ([e] ++ es) lbl'
    rw [theta_app, theta_app, ih (fun d hd => eq _ (List.mem_cons_of_mem _ hd))]
    simp [loadValues, eq e List.mem_cons_self]

theorem theta_map_fst (es : List Event) (lbl : Event → Action) :
    (loadValues es lbl).map Prod.fst = es.filter (fun e => (lbl e).isRead) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (loadValues ([e] ++ es) lbl).map Prod.fst = _
    rw [theta_app, List.map_append, ih]
    cases hl : (lbl e).label <;> simp [loadValues, Action.isRead, hl]

/-- Coq list difference filters every copy of a name occurring in the second list. -/
theorem theta_list_minus (es ds : List Event) (lbl : Event → Action) :
    loadValues (es.filter fun e => decide (e ∉ ds)) lbl =
      (loadValues es lbl).filter (fun ev => decide (ev ∉ loadValues ds lbl)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change _ = (loadValues ([e] ++ es) lbl).filter _
    rw [theta_app, List.filter_append, ← ih, List.filter_cons]
    cases hl : (lbl e).label with
    | load b μ x v =>
      have hv : (e, v) ∈ loadValues ds lbl ↔ e ∈ ds := by
        rw [mem_loadValues]
        exact ⟨And.left, fun he => ⟨he, b, μ, x, hl⟩⟩
      have one : loadValues [e] lbl = [(e, v)] := by simp [loadValues, hl]
      by_cases he : e ∈ ds
      · simp [he, one, hv]
      · simp [he, one, hv]
        simp [loadValues, hl]
    | store _ _ _ _ | fence _ =>
      have one : loadValues [e] lbl = [] := by simp [loadValues, hl]
      by_cases he : e ∈ ds
      · simp [he, one]
      · simp [he, one]
        simp [loadValues, hl]

theorem mem_theta (P : Model) (e : Event) (v : Value) :
    (e, v) ∈ P.theta ↔ e ∈ P.events ∧ ∃ b μ x, (P.label e).label = .load b μ x v :=
  mem_loadValues P.events P.label e v

theorem theta_functional (P : Model) {e : Event} {u v : Value}
    (hu : (e, u) ∈ P.theta) (hv : (e, v) ∈ P.theta) : u = v :=
  theta_func_list P.events P.label hu hv

/-- Right-folded substitution evaluates by updating the world left to right. -/
theorem eval_substERegValList (vs : List (Event × Value)) (p : Formula) (w : World) :
    (p.substERegValList vs).eval w =
      p.eval (vs.foldl (fun a ev => a.setEReg ev.1 ev.2) w) := by
  induction vs generalizing w with
  | nil => rfl
  | cons ev vs ih =>
    change ((p.substERegValList vs).substERegVal ev.1 ev.2).eval w = _
    rw [eval_substERegVal, ih, List.foldl_cons]

private theorem fold_value (vs : List (Event × Value)) (w : World) (e : Event) (v : Value)
    (h : w.ereg e = v ∨ (e, v) ∈ vs) (unique : ∀ u, (e, u) ∈ vs → u = v) :
    (vs.foldl (fun a ev => a.setEReg ev.1 ev.2) w).ereg e = v := by
  induction vs generalizing w with
  | nil => simpa using h
  | cons ev vs ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun u hu => unique u (List.mem_cons_of_mem _ hu))
    obtain ⟨d, u⟩ := ev
    by_cases eq : d = e
    · subst d
      left
      simpa [World.setEReg] using unique u List.mem_cons_self
    · simpa [World.setEReg, eq, Ne.symm eq] using h

private theorem fold_agrees (vs : List (Event × Value)) (w : World)
    (agree : ∀ e v, (e, v) ∈ vs → w.ereg e = v) :
    vs.foldl (fun a ev => a.setEReg ev.1 ev.2) w = w := by
  induction vs with
  | nil => rfl
  | cons ev vs ih =>
    have unchanged : w.setEReg ev.1 ev.2 = w := by
      have eq := agree ev.1 ev.2 List.mem_cons_self
      have same : (fun d => if ev.1 = d then ev.2 else w.ereg d) = w.ereg := by
        funext d
        by_cases h : ev.1 = d <;> simp [← eq, h]
      simp [World.setEReg, same]
    rw [List.foldl_cons, unchanged]
    exact ih (fun e v he => agree e v (List.mem_cons_of_mem _ he))

/-- Def. A.1 and the substitution test in Pomset.v agree even with duplicate IDs. -/
theorem consistent_iff (P : Model) (p : Formula) :
    P.Consistent p ↔ ∃ w, P.Agrees w ∧ p.Holds w := by
  unfold Model.Consistent Formula.Satisfiable Formula.Holds
  simp only [eval_substERegValList]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨_, ?_, hw⟩
    exact fun e v hv => fold_value _ w e v (.inr hv) (fun _ hu => theta_functional P hu hv)
  · rintro ⟨w, h, hw⟩
    exact ⟨w, by rw [fold_agrees _ _ h]; exact hw⟩

/-- Coq label consistency follows from a tautology, with no WF premise. -/
theorem tautology_lconsistent (P : Model) {p : Formula} (taut : p.Tautology) : P.Consistent p := by
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  refine ⟨w, ?_⟩
  rw [Formula.Holds, eval_substERegValList]
  exact taut _

theorem lconsistent_mori (P : Model) {p q : Formula} (h : p.Entails q) :
    P.Consistent p → P.Consistent q := by
  rw [consistent_iff, consistent_iff]
  exact fun ⟨w, a, hp⟩ => ⟨w, a, h w hp⟩

theorem lconsistent_disj (P : Model) {p q : Formula} (h : P.Consistent p ∨ P.Consistent q) :
    P.Consistent (p.disj q) :=
  h.elim (lconsistent_mori P (fun w hw => (holds_disj w p q).mpr (.inl hw)))
    (lconsistent_mori P (fun w hw => (holds_disj w p q).mpr (.inr hw)))

/-- Label agreement constrains event registers, leaving Q free. -/
theorem q_lconsistent (P : Model) (x : Loc) : P.Consistent (.q x) := by
  obtain ⟨w, a, _⟩ := (consistent_iff P .tt).mp (tautology_lconsistent P holds_tt)
  exact (consistent_iff _ _).mpr ⟨w.setQ x true, a, by simp [Formula.Holds, Formula.eval, World.setQ]⟩

theorem equivalent_theta {P Q : Model} (h : P.Equivalent Q) (e : Event) (v : Value) :
    (e, v) ∈ P.theta ↔ (e, v) ∈ Q.theta := by
  rw [mem_theta, mem_theta, h.events, h.label]

theorem consistent_equiv {P Q : Model} (h : P.Equivalent Q) {a b : Formula}
    (eqv : a.Equiv b) : P.Consistent a ↔ Q.Consistent b := by
  rw [consistent_iff, consistent_iff]
  simp only [Model.Agrees, equivalent_theta h]
  exact exists_congr fun w => and_congr_right (fun _ => eqv w)

theorem enabled_equiv {P Q : Model} (h : P.Equivalent Q) : P.enabled.Equiv Q.enabled := by
  intro w
  simp [Model.enabled]
  simp only [h.events, h.pre _ w]

private theorem wf_transport {P Q : Model} (h : P.Equivalent Q) (wf : P.WF) : Q.WF := by
  have eq : P.support = Q.support := funext fun e => propext (h.events e)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact fun D => pt_ext (wf.family.pt D) (h.transform D)
  · intro C D le p w
    rw [← h.transform _ _ w, ← h.transform _ _ w]
    exact wf.family.mono C D (eq.symm ▸ le) p w
  · intro D p
    rw [← consistent_equiv h (h.transform D p), ← consistent_equiv h (a := p) (fun _ => Iff.rfl)]
    exact wf.reflects D p
  · intro e he v D p w
    have ext := wf.external e (fun hp => he ((h.events e).mp hp)) v D p w
    rw [← pt_respects (pt_substERegVal e v) (h.transform D p) w, ← h.transform _ _ w]
    exact ext
  · intro w
    rw [← eq, ← h.transform _ _ w, ← h.termination w]
    exact wf.term w
  · intro e he w
    rw [← h.pre e w]
    exact wf.outside e (fun hp => he ((h.events e).mp hp)) w

theorem wf_equiv {P Q : Model} (h : P.Equivalent Q) : P.WF ↔ Q.WF :=
  ⟨wf_transport h, wf_transport (equivalent_symm h)⟩

/-! ## Extending the label constraints -/

theorem external_list {A : Model} (wf : A.WF) (xs : List (Event × Value))
    (outside : ∀ ev ∈ xs, ev.1 ∉ A.events) (D : EventSet) (p : Formula) :
    ((A.transform D p).substERegValList xs).Equiv (A.transform D (p.substERegValList xs)) := by
  induction xs with
  | nil => exact fun _ => Iff.rfl
  | cons ev xs ih =>
    have step := ih (fun a ha => outside a (List.mem_cons_of_mem _ ha))
    intro w
    exact (pt_respects (pt_substERegVal ev.1 ev.2) step w).trans
      (wf.external ev.1 (outside ev List.mem_cons_self) ev.2 D _ w)

private theorem consistent_extend {A P : Model} (sub : ∀ e ∈ A.events, e ∈ P.events)
    (lbl : ∀ e ∈ A.events, P.label e = A.label e) (p : Formula) :
    P.Consistent p ↔
      A.Consistent (p.substERegValList (P.theta.filter fun ev => decide (ev.1 ∉ A.events))) := by
  let xs := P.theta.filter fun ev => decide (ev.1 ∉ A.events)
  have mem (e : Event) (v : Value) : (e, v) ∈ xs ↔ (e, v) ∈ P.theta ∧ e ∉ A.events := by
    simp [xs]
  have localLabel (e : Event) (v : Value) (he : e ∈ A.events) :
      (e, v) ∈ P.theta ↔ (e, v) ∈ A.theta := by
    simp [mem_theta, sub _ he, he, lbl _ he]
  change P.Consistent p ↔ A.Consistent (p.substERegValList xs)
  rw [consistent_iff, consistent_iff]
  simp only [Formula.Holds, eval_substERegValList]
  constructor
  · rintro ⟨w, hw, hp⟩
    refine ⟨w, ?_, ?_⟩
    · intro e v hv
      exact hw e v ((localLabel _ _ ((mem_theta _ _ _).mp hv).1).mpr hv)
    · rw [fold_agrees xs w (fun e v hv => hw e v ((mem e v).mp hv).1)]
      exact hp
  · rintro ⟨w, hw, hp⟩
    refine ⟨_, ?_, hp⟩
    intro e v hv
    apply fold_value xs w e v _ (fun u hu => theta_functional P ((mem e u).mp hu).1 hv)
    by_cases he : e ∈ A.events
    · exact .inl (hw e v ((localLabel _ _ he).mp hv))
    · exact .inr ((mem e v).mpr ⟨hv, he⟩)

/-- Reflection of consistency survives additional load labels on fresh
names. Their substitutions commute through the smaller transformer. -/
theorem reflects_in {A P : Model} (wf : A.WF) (sub : ∀ e ∈ A.events, e ∈ P.events)
    (lbl : ∀ e ∈ A.events, P.label e = A.label e) (D : EventSet) (p : Formula)
    (h : P.Consistent (A.transform D p)) : P.Consistent p := by
  let xs := P.theta.filter fun ev => decide (ev.1 ∉ A.events)
  have outside : ∀ ev ∈ xs, ev.1 ∉ A.events := by simp [xs]
  have ext := external_list wf xs outside D p
  apply (consistent_extend sub lbl p).mpr
  apply wf.reflects D
  exact (consistent_equiv (equivalent_refl A) ext).mp ((consistent_extend sub lbl _).mp h)

end Silmaril.Proofs.Semantics.PwT
