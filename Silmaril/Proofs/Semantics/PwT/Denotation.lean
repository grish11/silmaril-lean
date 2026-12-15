module

public import Silmaril.Semantics.PwT.Denotation.Defs
public import Silmaril.Semantics.PwT.Model.Thms
public import Silmaril.Semantics.PwT.Substitution.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## Valuation updates -/

private theorem holds_external (p : Formula) (w : World) (e : Event) (v : Value) :
    (p.substERegVal e v).Holds w ↔ p.Holds (w.setEReg e v) := by
  simp [Formula.Holds]

private theorem holds_assign (p : Formula) (w : World) (r : Reg) (m : Expr) :
    (p.substReg r m).Holds w ↔ p.Holds (w.setReg r (m.eval w)) := by
  simp [Formula.Holds]

private theorem expr_external (m : Expr) (h : m.usedERegs = []) (w : World) (e : Event) (v : Value) :
    m.eval (w.setEReg e v) = m.eval w := by
  cases m <;> first | rfl | contradiction

theorem eval_noERegs (p : Formula) (h : p.usedERegs = []) (w : World) (e : Event) (v : Value) :
    p.eval (w.setEReg e v) = p.eval w := by
  induction p with
  | eqEE m n =>
    simp [Formula.usedERegs, Formula.usedExprs] at h
    simp only [Formula.eval, expr_external m h.1, expr_external n h.2]
  | eqLE x m =>
    simp [Formula.usedERegs, Formula.usedExprs] at h
    simp only [Formula.eval, expr_external m h]
    rfl
  | q _ | ff => rfl
  | neg _ ih => simp only [Formula.eval, ih h]
  | disj a b ia ib =>
    simp only [Formula.usedERegs, Formula.usedExprs, List.flatMap_append, List.append_eq_nil_iff] at h
    simp only [Formula.eval, ia h.1, ib h.2]

/-- A deterministic update sufficient for all the logical fields of wf.
It must preserve read-label agreement and commute with external updates. -/
theorem wf_update (P : Model) (f : World → World)
    (run : ∀ D p w, (P.transform D p).Holds w ↔ p.Holds (f w))
    (agree : ∀ w, P.Agrees w → P.Agrees (f w))
    (commute : ∀ e ∉ P.events, ∀ v w, f (w.setEReg e v) = (f w).setEReg e v)
    (outside : ∀ e ∉ P.events, (P.pre e).Equiv .tt) : P.WF := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, outside⟩
  · intro D
    apply pt_update f
    intro w p
    exact Bool.eq_iff_iff.mpr (run D p w)
  · intro C D _ p w hp
    exact (run D p w).mpr ((run C p w).mp hp)
  · intro D p hc
    obtain ⟨w, hw, hp⟩ := (consistent_iff P _).mp hc
    exact (consistent_iff P p).mpr ⟨f w, agree w hw, (run D p w).mp hp⟩
  · intro e he v D p w
    rw [holds_external, run, run, holds_external, commute e he]
  · exact fun w _ => (run _ _ w).mpr (holds_tt _)

theorem skip_wf {P : Model} (h : Skip P) : P.WF :=
  wf_update P id h.transform (fun _ a => a) (fun _ _ _ _ => rfl) (fun e _ => h.pre e)

theorem fence_wf {P : Model} {α : ThreadId} {μ : Mode} (h : Fence P α μ) : P.WF :=
  wf_update P id h.transform (fun _ a => a) (fun _ _ _ _ => rfl) (fun e _ => h.pre e)

theorem assign_wf {P : Model} {r : Reg} {m : Expr} (h : Assign P r m) : P.WF := by
  refine wf_update P (fun w => w.setReg r (m.eval w)) ?_ (fun _ a => a) ?_
    (fun e _ => h.effect.pre e)
  · intro D p w
    exact (h.effect.transform D p w).trans (holds_assign p w r m)
  · intro e _ v w
    rw [expr_external m h.noERegs]
    rfl

theorem write_wf {P : Model} {α : ThreadId} {x : Loc} {m : Expr} {μ : Mode} {v : Event → Value}
    (h : Write P α x m μ v) : P.WF := by
  let f := fun w : World => (w.setQ x (P.enabled.eval w)).setLoc x (m.eval w)
  refine wf_update P f ?_ (fun _ a => a) ?_ h.outside
  · intro D p w
    rw [h.transform D p w]
    have same : m.eval (w.setQ x (P.enabled.eval w)) = m.eval w := by cases m <;> rfl
    simp [Formula.Holds, writePT, f, same]
  · intro e _ u w
    have invariant (d : Event) : (P.pre d).Holds (w.setEReg e u) ↔ (P.pre d).Holds w :=
      (holds_external _ _ _ _).symm.trans (h.invariant d e u w)
    have stable : P.enabled.eval (w.setEReg e u) = P.enabled.eval w := by
      apply Bool.eq_iff_iff.mpr
      change P.enabled.Holds _ ↔ P.enabled.Holds _
      simp only [Model.enabled, holds_disjList, List.mem_map]
      grind
    unfold f
    rw [stable, expr_external m h.noERegs]
    rfl

/-! ## Read -/

/-- A common transformer for every fallback forces guard coverage. A
fresh ordinary register can vary independently of the finite guard list. -/
theorem readPT_cover (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (D : EventSet) [DecidablePred D] (S : Transformer)
    (h : ∀ s p, (S p).Equiv (readPT es r x v g D s p)) :
    (Formula.disjList (es.map g)).Tautology := by
  let guards := Formula.disjList (es.map g)
  let ids := (r :: guards.usedRegs).map Subtype.val
  have big (a : Reg) (ha : a ∈ r :: guards.usedRegs) : a.val < Event.fresh ids :=
    lt_fresh ids a.val (List.mem_map_of_mem ha)
  let t : Reg := ⟨Event.fresh ids, Nat.lt_trans r.property (big r List.mem_cons_self)⟩
  have fresh : t ∉ r :: guards.usedRegs := fun ht => Nat.lt_irrefl _ (big t ht)
  have tr : t ≠ r := fun eq => fresh (List.mem_cons.mpr (.inl eq))
  intro w
  by_contra off
  change ¬ guards.Holds w at off
  let z := w.setReg t (w.reg r + 1)
  have inactive : ¬ guards.Holds z := by
    have eq := Formula.nin_subst_reg guards t (.val (w.reg r + 1))
      (fun ht => fresh (List.mem_cons_of_mem _ ht))
    exact fun hz => off (eq ▸ (holds_assign guards w t (.val (w.reg r + 1))).mpr hz)
  have absent (e : Event) (he : e ∈ es) : ¬ (g e).Holds z := fun hg =>
    inactive ((holds_disjList _ _).mpr ⟨g e, List.mem_map_of_mem he, hg⟩)
  let p := Formula.eqEE (.reg r) (.val (w.reg r))
  have fallback (s : Reg) : (S p).Holds z ↔ z.reg s = w.reg r := by
    rw [h s p z, holds_readPT]
    simp +contextual [absent]
    simp [p, Formula.Holds, Formula.eval, Expr.eval, World.setReg]
  have clash := (fallback r).symm.trans (fallback t)
  simp [z, World.setReg, tr] at clash

/-- R4 forces existence and R1 forces uniqueness by name, even with repeats. -/
theorem read_unique {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g) (w : World) :
    ∃! e, e ∈ P.events ∧ (g e).Holds w := by
  classical
  have cover := readPT_cover P.events r x v g P.support (P.transform P.support)
    (fun s p => rd.transform _ p s)
  obtain ⟨a, ha, hg⟩ := (holds_disjList _ _).mp (cover w)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact ⟨e, ⟨he, hg⟩, fun f hf =>
    rd.exclusive f hf.1 e he ⟨w, (holds_conj _ _ _).mpr ⟨hf.2, hg⟩⟩⟩

/-- Changing the enumeration, including multiplicities, preserves R4.
Coq's `read_τ_def_more` obtains this hypothesis from model equivalence. -/
theorem read_τ_def_more {es ds : List Event} (same : ∀ e, e ∈ es ↔ e ∈ ds)
    (r : Reg) (x : Loc) (v : Event → Value) (g : Event → Formula)
    (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) :
    (readPT es r x v g D s p).Equiv (readPT ds r x v g D s p) := by
  intro w
  simp only [holds_readPT, same]

/-- Bind every alternative to its labelled value. Additional bindings are
allowed. The bound interpretation is independent of the index. -/
theorem holds_bound_readPT (es : List Event) (r : Reg) (x : Loc) (v : Event → Value)
    (g : Event → Formula) (xs : List (Event × Value)) (fn : Functional xs)
    (hit : ∀ e ∈ es, (e, v e) ∈ xs)
    (fresh : ∀ e ∈ es, ∀ f ∈ (g e).usedERegs, f ∉ xs.map Prod.fst)
    (D : EventSet) [DecidablePred D] (s : Reg) (p : Formula) (w : World) :
    ((readPT es r x v g D s p).substERegValList xs).Holds w ↔
      (∀ e ∈ es, (g e).Holds w → ((p.substERegValList xs).substReg r (.val (v e))).Holds w) ∧
      ((∀ e ∈ es, ¬ (g e).Holds w) → ((p.substERegValList xs).substReg r (.reg s)).Holds w) := by
  let z := xs.foldl (fun a ev => a.setEReg ev.1 ev.2) w
  have bind (q : Formula) : q.Holds z ↔ (q.substERegValList xs).Holds w := by
    simp only [Formula.Holds, eval_substERegValList, z]
  have guard (e : Event) (he : e ∈ es) : (g e).Holds z ↔ (g e).Holds w := by
    rw [bind, Formula.nin_subst_ereg_val_list _ _ (fresh e he)]
  have fires (e : Event) (he : e ∈ es) (b : Bool) :
      (readCase r x e (v e) b p).Holds z ↔
        ((p.substERegValList xs).substReg r (.val (v e))).Holds w := by
    have hv : (Formula.eqEE (.val (v e)) (.ereg e)).Holds z := by
      rw [bind, Formula.subst_ereg_val_list_alt, Formula.mapExpr, Expr.bind_hit fn (hit e he),
        Expr.nin_bind (.val _) xs (by simp [Expr.usedERegs])]
      exact BEq.rfl
    have post := Formula.compose_subst_ereg_val_list_subst_reg p r fn (hit e he)
    cases b <;> simp [readCase, hv, ← post, ← bind]
  rw [← bind, holds_readPT, bind (p.substReg r (.reg s)),
    Formula.subst_ereg_val_list_subst_reg_commute _ _ _ _ (by simp [Expr.usedERegs])]
  simp +contextual only [guard, fires]

/-- For a Coq READ at θ, only the selected alternative matters.
The original postcondition receives the full label substitution. -/
theorem read_bound {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (D : EventSet) (p : Formula) (w : World) :
    ((P.transform D p).substERegValList P.theta).Holds w ↔
      ∃ e ∈ P.events, (g e).Holds w ∧ ((p.substERegValList P.theta).substReg r (.val (v e))).Holds w := by
  classical
  have fn : Functional P.theta := fun hu hv => theta_functional P hu hv
  have hit (e : Event) (he : e ∈ P.events) : (e, v e) ∈ P.theta :=
    (mem_theta _ _ _).mpr ⟨he, false, μ, x, congrArg Action.label (rd.label e he)⟩
  rw [Formula.subst_ereg_val_list_more P.theta (rd.transform D p r) w,
    holds_bound_readPT _ _ _ _ _ _ fn hit (by simp [rd.noERegs])]
  obtain ⟨e, ⟨he, hg⟩, unique⟩ := read_unique rd w
  constructor
  · exact fun h => ⟨e, he, hg, h.1 e he hg⟩
  · rintro ⟨f, hf, hgf, post⟩
    rw [unique f ⟨hf, hgf⟩] at post
    refine ⟨?_, fun h => (h e he hg).elim⟩
    intro d hd hgd
    rwa [unique d ⟨hd, hgd⟩]

theorem holds_readCase (r : Reg) (x : Loc) (e : Event) (v : Value) (dep : Bool)
    (p : Formula) (w : World) :
    (readCase r x e v dep p).Holds w ↔
      ((w.q x → v = w.ereg e ∨ (dep = false ∧ w.loc x = w.ereg e)) →
        p.Holds (w.setReg r (w.ereg e))) := by
  cases dep <;> simp only [readCase, holds_impl, holds_assign, Bool.false_eq_true, ↓reduceIte,
    holds_disj] <;> simp [Formula.Holds, Formula.eval, Expr.eval]

theorem read_nonempty {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) : P.events ≠ [] := by
  intro empty
  apply readPT_empty_impossible r x v g (fun _ => False) (P.transform (fun _ => False))
  intro s p
  simpa [empty] using h.transform (fun _ => False) p s

/-- Even acquiring reads have tautological termination under Coq R4 and R5. -/
theorem read_terminates {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) :
    P.termination.Tautology := by
  intro w
  apply (h.termination w).mpr
  simp [read_nonempty h]

private theorem read_reflects {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) (D : EventSet)
    (p : Formula) (hc : P.Consistent (P.transform D p)) : P.Consistent p := by
  classical
  obtain ⟨w, agree, hw⟩ := (consistent_iff P _).mp hc
  rw [h.transform D p r w, holds_readPT] at hw
  apply (consistent_iff P p).mpr
  by_cases active : ∃ e ∈ P.events, (g e).Holds w
  · obtain ⟨e, he, hg⟩ := active
    have label := congrArg Action.label (h.label e he)
    have hit := agree e (v e) ((mem_theta P e _).mpr ⟨he, false, μ, x, label⟩)
    have post := (holds_readCase _ _ _ _ _ _ _).mp (hw.1 e he hg)
    exact ⟨w.setReg r (w.ereg e), agree, post (fun _ => .inl hit.symm)⟩
  · have post := hw.2 (fun e he hg => active ⟨e, he, hg⟩)
    exact ⟨w.setReg r (w.reg r), agree, (holds_assign _ _ _ _).mp post⟩

private theorem read_external {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g)
    (e : Event) (he : e ∉ P.events) (u : Value) (D : EventSet) (p : Formula) :
    ((P.transform D p).substERegVal e u).Equiv (P.transform D (p.substERegVal e u)) := by
  classical
  intro w
  rw [holds_external, h.transform D _ r _, h.transform D _ r _, holds_readPT, holds_readPT]
  have guardEq (d : Event) : (g d).Holds (w.setEReg e u) ↔ (g d).Holds w := by
    simp only [Formula.Holds, eval_noERegs _ (h.noERegs d)]
  have same (d : Event) (hd : d ∈ P.events) : (w.setEReg e u).ereg d = w.ereg d := by
    have ne : e ≠ d := fun eq => he (eq ▸ hd)
    simp [World.setEReg, ne]
  simp only [guardEq, holds_readCase, holds_assign, holds_external]
  apply and_congr
  · apply forall_congr'; intro d
    apply imp_congr_right; intro hd
    rw [same d hd]
    rfl
  · rfl

theorem read_wf {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) : P.WF := by
  classical
  refine ⟨family_read _ r x v g r h.exclusive (fun D _ p => h.transform D p r),
    read_reflects h, read_external h, ?_, h.outside⟩
  intro w _
  rw [h.transform _ _ r w, holds_readPT]
  simp [holds_readCase, holds_assign]

/-! ## Statement judgments -/

theorem dep_union {P A B : Model} (h : Union P A B) {d e : Event}
    (edge : A.dep d e ∨ B.dep d e) : P.dep d e :=
  edge.elim (fun a => ((h.left d e).mpr a).2.2) (fun b => ((h.right d e).mpr b).2.2)

theorem skip_init : Skip Model.init :=
  ⟨rfl, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem init_wf : Model.init.WF := skip_wf skip_init

/-- Semantics.v, semantics_wf. No global syntactic restriction on the statement. -/
theorem denotes_wf {α : ThreadId} {s : Stmt} {P : Model} (h : Denotes α s P) : P.WF := by
  cases h with
  | skip h => exact skip_wf h
  | assign h => exact assign_wf h
  | fence h => exact fence_wf h
  | write h => exact write_wf h
  | read h => exact read_wf h
  | par _ _ h | seq _ _ h | ite _ _ h => exact h.wf

/-- Q is unconstrained in the outer world. A bare read cannot by itself
satisfy Coq's completeness criterion. -/
theorem read_incomplete {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) : ¬ P.Complete := by
  intro complete
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil P.events (read_nonempty h)
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  have q := h.pre e w (complete.pre e he w)
  simp [readPre, he, Formula.Holds, Formula.eval, w] at q

/-! ## Congruence of the sequential rule (Semantics.v) -/

theorem pomset_union_more {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') : Union P A B ↔ Union P' A' B' := by
  constructor <;> rintro ⟨es, left, right⟩ <;> constructor
  all_goals simp only [p.events, a.events, b.events, p.dep, a.dep, b.dep] at *; assumption

theorem label_union_more {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') :
    LabelUnion P A B ↔ LabelUnion P' A' B' := by
  constructor <;> rintro ⟨left, right⟩ <;> constructor
  all_goals simp only [a.events, b.events, p.label, a.label, b.label] at *; assumption

/-- Coq's I3 respects both operand equivalences, including changes to multiplicity. -/
theorem if_κ_def_more {A A' B B' : Model} (a : A.Equivalent A') (b : B.Equivalent B')
    (g : Formula) (e : Event) : (ifPre A B g e).Equiv (ifPre A' B' g e) := by
  intro w
  by_cases l : e ∈ A'.events <;> by_cases r : e ∈ B'.events <;>
    simp [ifPre, a.events, b.events, l, r, a.pre e w, b.pre e w]

private theorem if_transport {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') {g : Formula} (h : Branch P A B g) :
    Branch P' A' B' g := by
  refine ⟨(pomset_union_more p a b).mp h.union, (label_union_more p a b).mp h.labels,
    ?_, ?_, ?_, (wf_equiv p).mp h.wf⟩
  · intro e w; rw [← p.pre e w, h.pre e w, if_κ_def_more a b g e w]
  · intro D q w
    simp [← p.transform D q w, h.transform D q w, choose, a.transform D q w, b.transform D q w]
  · intro w; simp [← p.termination w, h.termination w, a.termination w, b.termination w]

/-- Coq's IFF respects equivalence in the result and both arms. -/
theorem if_more {P P' A A' B B' : Model} (p : P.Equivalent P') (a : A.Equivalent A')
    (b : B.Equivalent B') (g : Formula) : Branch P A B g ↔ Branch P' A' B' g :=
  ⟨if_transport p a b, if_transport (equivalent_symm p) (equivalent_symm a) (equivalent_symm b)⟩

/-- Coq's `seq_κ_def_more`. Only the left transformer needs lawfulness. -/
theorem seq_κ_def_more {A A' B B' : Model} {r r' : Event → Event → Prop} {f f' : Event → Action}
    (wf : A.WF) (a : A.Equivalent A') (b : B.Equivalent B')
    (edge : ∀ d e, r d e ↔ r' d e) (lbl : ∀ e, f e = f' e) (e : Event) :
    (seqPre A.events B.events f r A.pre B.pre A.transform e).Equiv
      (seqPre A'.events B'.events f' r' A'.pre B'.pre A'.transform e) := by
  intro w
  have k (D : EventSet) : (A.transform D (B.pre e)).Holds w ↔
      (A'.transform D (B'.pre e)).Holds w :=
    (pt_respects (wf.family.pt D) (b.pre e) w).trans (a.transform D _ w)
  by_cases ha : e ∈ A'.events <;> by_cases hb : e ∈ B'.events <;>
    simp only [seqPre, lbl, edge, a.events, b.events, ha, hb, ↓reduceIte, holds_disj, a.pre e w, k]

private theorem seq_transport {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') (h : Seq P A B) : Seq P' A' B' := by
  refine ⟨(pomset_union_more p a b).mp h.union, (label_union_more p a b).mp h.labels,
    ?_, ?_, ?_, (wf_equiv p).mp h.wf, (wf_equiv a).mp h.wfLeft⟩
  · intro e w
    rw [← p.pre e w, h.pre e w]
    exact seq_κ_def_more h.wfLeft a b p.dep p.label e w
  · intro D ψ w
    rw [← p.transform D ψ w, h.transform D ψ w]
    exact (pt_respects (h.wfLeft.family.pt D) (b.transform D ψ) w).trans (a.transform D _ w)
  · intro w
    have es : A.support = A'.support := funext fun e => propext (a.events e)
    rw [← p.termination w, h.termination w, seqTerm, seqTerm, holds_conj, holds_conj,
      a.termination w, es, pt_respects (h.wfLeft.family.pt _) b.termination w, a.transform _ _ w]

/-- The relational rule is invariant under equivalence in all three arguments. -/
theorem seq_more {P P' A A' B B' : Model} (p : P.Equivalent P')
    (a : A.Equivalent A') (b : B.Equivalent B') : Seq P A B ↔ Seq P' A' B' :=
  ⟨seq_transport p a b, seq_transport (equivalent_symm p) (equivalent_symm a) (equivalent_symm b)⟩

/-! ## Changing the representative of the result -/

private theorem sameEmpty {P Q : Model} (eq : P.Equivalent Q) : P.events = [] ↔ Q.events = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, eq.events]

private theorem empty_transport {P Q : Model} (eq : P.Equivalent Q) {T : Transformer}
    (h : EmptyEffect P T) : EmptyEffect Q T :=
  ⟨(sameEmpty eq).mp h.events, fun D p w => (eq.transform D p w).symm.trans (h.transform D p w),
    fun w => (eq.termination w).symm.trans (h.termination w),
    fun e w => (eq.pre e w).symm.trans (h.pre e w)⟩

private theorem union_transport {P Q A B : Model} (eq : P.Equivalent Q)
    (h : Union P A B) : Union Q A B :=
  (pomset_union_more eq (equivalent_refl A) (equivalent_refl B)).mp h

private theorem labels_transport {P Q A B : Model} (eq : P.Equivalent Q)
    (h : LabelUnion P A B) : LabelUnion Q A B :=
  (label_union_more eq (equivalent_refl A) (equivalent_refl B)).mp h

private theorem read_transport {P Q : Model} (eq : P.Equivalent Q) {α : ThreadId} {r : Reg}
    {μ : Mode} {x : Loc} {v : Event → Value} {g : Event → Formula} (h : Read P α r μ x v g) :
    Read Q α r μ x v g := by
  refine ⟨?_, ?_, ?_, ((wf_equiv eq).mp (read_wf h)).outside, ?_, ?_, ?_, h.noERegs⟩
  · simpa only [Exclusive, ← eq.events] using h.exclusive
  · simpa only [← eq.events, ← eq.label] using h.label
  · intro e w
    rw [← eq.pre e w]
    simpa only [readPre, ← eq.events] using h.pre e w
  · intro D _ p s w
    rw [← eq.transform D p w, h.transform D p s w]
    exact read_τ_def_more eq.events r x v g D s p w
  · intro w
    have ne : Q.events ≠ [] := fun hq => read_nonempty h ((sameEmpty eq).mpr hq)
    simp [ne, ← eq.termination w, read_terminates h w]
  · simpa only [← eq.dep] using h.dep

/-- Coq's READ morphism keeps the values and guards fixed. -/
theorem read_more {P Q : Model} (eq : P.Equivalent Q) (α : ThreadId) (r : Reg)
    (μ : Mode) (x : Loc) (v : Event → Value) (g : Event → Formula) :
    Read P α r μ x v g ↔ Read Q α r μ x v g :=
  ⟨read_transport eq, read_transport (equivalent_symm eq)⟩

/-- Coq's SKIP morphism keeps the empty effect up to model equivalence. -/
theorem skip_more {P Q : Model} (eq : P.Equivalent Q) : Skip P ↔ Skip Q :=
  ⟨empty_transport eq, empty_transport (equivalent_symm eq)⟩

/-- With fixed expression, values and name, membership alone determines W3. -/
theorem write_κ_def_more {P Q : Model} (eq : P.Equivalent Q) (m : Expr)
    (v : Event → Value) (e : Event) : (writePre P m v e).Equiv (writePre Q m v e) := by
  intro w; simp only [writePre, eq.events]

private theorem write_transport {P Q : Model} (eq : P.Equivalent Q) {α : ThreadId} {x : Loc}
    {m : Expr} {μ : Mode} {v : Event → Value} (h : Write P α x m μ v) : Write Q α x m μ v := by
  refine ⟨?_, ?_, ?_, ((wf_equiv eq).mp (write_wf h)).outside, ?_, ?_, ?_, ?_, h.noERegs, ?_⟩
  · intro i hi j hj sat
    obtain ⟨w, hw⟩ := sat
    rw [holds_conj, ← eq.pre _ w, ← eq.pre _ w, ← holds_conj] at hw
    exact h.exclusive i ((eq.events i).mpr hi) j ((eq.events j).mpr hj) ⟨w, hw⟩
  · simpa only [← eq.events, ← eq.label] using h.label
  · intro e w
    rw [← eq.pre e w]
    exact fun p => (write_κ_def_more eq m v e w).mp (h.pre e w p)
  · intro e d u w
    rw [← pt_respects (pt_substERegVal d u) (eq.pre e) w, ← eq.pre e w]
    exact h.invariant e d u w
  · intro D p w
    rw [← eq.transform D p w, h.transform D p w]
    have same : P.enabled.eval w = Q.enabled.eval w := Bool.eq_iff_iff.mpr (enabled_equiv eq w)
    simp only [writePT, Formula.Holds, eval_substQ, same]
  · exact fun w => (eq.termination w).symm.trans ((h.termination w).trans (enabled_equiv eq w))
  · simpa only [← eq.dep] using h.dep
  · simpa only [← eq.events] using h.possible

/-- Transport WRITE with the same label values, including nonminimal preconditions. -/
theorem write_more {P Q : Model} (eq : P.Equivalent Q) (α : ThreadId) (x : Loc)
    (m : Expr) (μ : Mode) (v : Event → Value) :
    Write P α x m μ v ↔ Write Q α x m μ v :=
  ⟨write_transport eq, write_transport (equivalent_symm eq)⟩

private theorem denotes_transport {P Q : Model} (eq : P.Equivalent Q) {α : ThreadId} {s : Stmt}
    (hs : Denotes α s P) : Denotes α s Q := by
  have wf := (wf_equiv eq).mp (denotes_wf hs)
  cases hs with
  | skip h => exact .skip (empty_transport eq h)
  | assign h => exact .assign ⟨empty_transport eq h.effect, h.noERegs⟩
  | fence h =>
    refine .fence ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [AtMostOne, ← eq.events] using h.events
    · simpa only [← eq.events, ← eq.label] using h.label
    · exact fun e w => (eq.pre e w).symm.trans (h.pre e w)
    · exact fun D p w => (eq.transform D p w).symm.trans (h.transform D p w)
    · intro w
      rw [← eq.termination w]
      simpa only [← sameEmpty eq] using h.termination w
    · simpa only [← eq.dep] using h.dep
  | read h => exact .read (read_transport eq h)
  | write h => exact .write (write_transport eq h)
  | par a b h =>
    exact .par a b ⟨union_transport eq h.union, h.disjoint, labels_transport eq h.labels,
      fun e w => (eq.pre e w).symm.trans (h.pre e w),
      fun D p w => (eq.transform D p w).symm.trans (h.transform D p w),
      fun w => (eq.termination w).symm.trans (h.termination w), wf, h.wfLeft⟩
  | seq a b h =>
    exact .seq a b (seq_transport eq (equivalent_refl _) (equivalent_refl _) h)
  | ite a b h =>
    exact .ite a b (if_transport eq (equivalent_refl _) (equivalent_refl _) h)

theorem denotes_equiv {P Q : Model} (eq : P.Equivalent Q) (α : ThreadId) (s : Stmt) :
    Denotes α s P ↔ Denotes α s Q :=
  ⟨denotes_transport eq, denotes_transport (equivalent_symm eq)⟩

/-! ## Skip identities -/

private theorem union_empty (P : Model) : Union P P Model.init := by
  refine ⟨fun e => by simp [Model.init, Model.ofNamed], ?_, ?_⟩
  · intro d e
    exact ⟨fun h => h.2.2, fun h => ⟨(dep_support P h).1, (dep_support P h).2, h⟩⟩
  · simp [Model.init, Model.ofNamed, Model.dep]

private theorem union_swap {P A B : Model} (h : Union P A B) : Union P B A :=
  ⟨fun e => (h.events e).trans or_comm, h.right, h.left⟩

theorem seq_init_right {P : Model} (wf : P.WF) : Seq P P Model.init := by
  refine ⟨union_empty P, ⟨fun _ _ => rfl, by simp [Model.init, Model.ofNamed]⟩,
    ?_, fun _ _ _ => Iff.rfl, ?_, wf, wf⟩
  · intro e w
    by_cases he : e ∈ P.events
    · simp [seqPre, Model.init, Model.ofNamed, he]
    · simpa [seqPre, Model.init, Model.ofNamed, he] using wf.outside e he w
  · intro w
    change P.termination.Holds w ↔ (P.termination.conj (P.transform P.support .tt)).Holds w
    rw [holds_conj]
    exact ⟨fun h => ⟨h, wf.term w h⟩, And.left⟩

theorem seq_init_left {P : Model} (wf : P.WF) : Seq P Model.init P := by
  refine ⟨union_swap (union_empty P), ⟨by simp [Model.init, Model.ofNamed], fun _ _ => rfl⟩,
    ?_, fun _ _ _ => Iff.rfl, ?_, wf, init_wf⟩
  · intro e w
    by_cases he : e ∈ P.events
    · simp [seqPre, Model.init, Model.ofNamed, he]
    · simpa [seqPre, Model.init, Model.ofNamed, he] using wf.outside e he w
  · intro w; simp [seqTerm, Model.init, Model.ofNamed]

private theorem empty_side {P A B : Model} (u : Union P A B)
    (labels : ∀ e ∈ A.events, P.label e = A.label e) (empty : B.events = []) :
    (∀ e, e ∈ P.events ↔ e ∈ A.events) ∧ (∀ e, P.label e = A.label e) ∧
      (∀ d e, P.dep d e ↔ A.dep d e) := by
  have events (e : Event) : e ∈ P.events ↔ e ∈ A.events := by simp [u.events, empty]
  refine ⟨events, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ A.events
    · exact labels e he
    · rw [label_outside A e he, label_outside P e (fun hp => he ((events e).mp hp))]
  · intro d e
    rw [← u.left]
    exact ⟨fun h => ⟨(events d).mp (dep_support P h).1, (events e).mp (dep_support P h).2, h⟩,
      fun h => h.2.2⟩

/-- Any representative of skip on the right gives an equivalent result. -/
theorem seq_skip_equiv_right {P A B : Model} (h : Seq P A B) (skip : Skip B) :
    P.Equivalent A := by
  obtain ⟨es, lab, ord⟩ := empty_side h.union h.labels.left skip.events
  refine ⟨es, lab, ?_, ?_, ?_, ord⟩
  · intro e w
    rw [h.pre e w]
    by_cases he : e ∈ A.events
    · simp [seqPre, skip.events, he]
    · simpa [seqPre, skip.events, he] using (h.wfLeft.outside e he w).symm
  · intro D p w
    exact (h.transform D p w).trans (pt_respects (h.wfLeft.family.pt D) (skip.transform D p) w)
  · intro w
    rw [h.termination w, seqTerm, holds_conj,
      pt_respects (h.wfLeft.family.pt _) skip.termination w]
    exact ⟨And.left, fun ha => ⟨ha, h.wfLeft.term w ha⟩⟩

theorem seq_skip_equiv_left {P A B : Model} (h : Seq P A B) (skip : Skip A) (wf : B.WF) :
    P.Equivalent B := by
  obtain ⟨es, lab, ord⟩ := empty_side (union_swap h.union) h.labels.right skip.events
  refine ⟨es, lab, ?_, ?_, ?_, ord⟩
  · intro e w
    rw [h.pre e w]
    by_cases he : e ∈ B.events
    · simp [seqPre, skip.events, he, skip.transform _ _ w]
    · simpa [seqPre, skip.events, he] using (wf.outside e he w).symm
  · intro D p w
    exact (h.transform D p w).trans (skip.transform D _ w)
  · intro w
    rw [h.termination w, seqTerm, holds_conj, skip.termination w, skip.transform _ _ w]
    simp

/-- Draft Lemma 4.5a for the Coq profile. Both directions keep P fixed. -/
theorem skip_seq_id_right (α : ThreadId) (s : Stmt) (P : Model) :
    Denotes α (.seq s .skip) P ↔ Denotes α s P := by
  constructor
  · intro h
    cases h with
    | seq a b ab =>
      cases b with
      | skip sk => exact (denotes_equiv (seq_skip_equiv_right ab sk) α s).mpr a
  · exact fun h => .seq h (.skip skip_init) (seq_init_right (denotes_wf h))

theorem skip_seq_id_left (α : ThreadId) (s : Stmt) (P : Model) :
    Denotes α (.seq .skip s) P ↔ Denotes α s P := by
  constructor
  · intro h
    cases h with
    | seq a b ab =>
      cases a with
      | skip sk => exact (denotes_equiv (seq_skip_equiv_left ab sk (denotes_wf b)) α s).mpr b
  · exact fun h => .seq (.skip skip_init) h (seq_init_left (denotes_wf h))

end Silmaril.Proofs.Semantics.PwT
