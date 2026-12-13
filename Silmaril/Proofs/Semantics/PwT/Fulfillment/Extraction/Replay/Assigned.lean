module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.Defs
import Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Thms
import Silmaril.Semantics.PwT.Fulfillment.Extraction.Thms
import Silmaril.Semantics.PwT.DraftSequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned

open Silmaril.Semantics Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment.Extraction
open Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned

variable {a : DraftRead} {v : Value} {B : Model}

private theorem dom (hv : v ∈ a.values) {w : World} (hw : a.InDomain w) :
    a.InDomain (w.setReg a.r v) := by
  refine ⟨hw.1, fun r => ?_, hw.2.2⟩
  change (if a.r = r then v else w.reg r) ∈ a.values
  split
  · exact hv
  · exact hw.2.1 r

private theorem update (p : Formula) (w : World) :
    (p.substReg a.r (.val v)).Holds w ↔ p.Holds (w.setReg a.r v) := by
  simp only [Formula.Holds, eval_substReg, Expr.eval]

private theorem laws (hv : v ∈ a.values) : a.LawsOn (assignment a v) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, ?_,
    fun _ _ _ _ _ _ h => h, fun _ _ h => h⟩
  intro D p q h w hw hp
  exact (update q w).mpr (h _ (dom hv hw) ((update p w).mp hp))

theorem prepend_seq (hv : v ∈ a.values) (hb : a.LawsOn B) :
    a.SeqOn (prepend a v B) (assignment a v) B := by
  refine ⟨laws hv, hb, ⟨?_, ?_, ?_⟩, ⟨?_, fun _ _ => rfl⟩, ?_, ?_,
    fun _ _ _ _ => Iff.rfl, ?_⟩
  · intro n
    change n ∈ B.events ↔ n ∈ [] ∨ n ∈ B.events
    simp
  · intro i j
    exact iff_of_false (fun h => List.not_mem_nil h.1) (fun ⟨hi, _⟩ => List.not_mem_nil hi)
  · exact fun _ _ => ⟨fun h => h.2.2, fun ⟨hi, hj, lt⟩ => ⟨hi, hj, hi, hj, lt⟩⟩
  · exact fun _ h => (List.not_mem_nil h).elim
  · intro n hn
    change (B.pre n).substReg a.r (.val v) = .ff
    rw [hb.outside n hn]
    rfl
  · intro n _ w _
    change _ ↔ (Formula.ff.disj ((prepend a v B).pre n)).Holds w
    simp
  · intro w _
    change _ ↔ (Formula.tt.conj (prepend a v B).termination).Holds w
    simp

private theorem full (hv : v ∈ a.values) (hb : a.CompleteOn B) :
    a.CompleteOn (prepend a v B) :=
  ⟨(prepend_seq hv hb.laws).lawsOn, fun n hn w hw => (update _ w).mpr (hb.pre n hn _ (dom hv hw)),
    fun w hw => (update _ w).mpr (hb.term _ (dom hv hw))⟩

/-- M8b transports pointwise by applying the old entailment in the updated world. -/
private def lift (hv : v ∈ a.values) (G : Presentation a B) : Presentation a (prepend a v B) where
  laws := (prepend_seq hv G.laws).lawsOn
  merge := G.merge
  supported := G.supported
  idem := G.idem
  label := G.label
  m8b := by
    intro e he comp w hw hp
    obtain ⟨c, hc, eq, ne, ok⟩ := G.m8b e he comp _ (dom hv hw) ((update ..).mp hp)
    exact ⟨c, hc, eq, ne, (update ..).mpr ok⟩
  po := G.po
  simple := G.simple
  irrefl := G.irrefl
  trans := G.trans

private theorem derive {α : ThreadId} {d e} (hv : v ∈ a.values)
    (h : Replay.Derives a α (Replay.program a (.reg a.r)) d e B) :
    Derives a α (program a v) d e (prepend a v B) := by
  have hb : a.LawsOn B := by cases h with | ite _ _ _ rule => exact rule.laws
  exact .seq hv h (prepend_seq hv hb)

theorem reachable (α : ThreadId) (hv : v ∈ a.values) :
    ∃ F : Presentation a (extended a α v), Witness a α v F := by
  obtain ⟨G, g, complete, pb, localPo, comp, _⟩ := Replay.reachable a α (.reg a.r) (.inl rfl)
  refine ⟨lift hv G, derive hv g.merged, derive hv g.replayed, full hv g.originalComplete, g.fresh,
    ⟨g.union.events, g.union.left, g.union.right⟩, ⟨g.labels.left, g.labels.right⟩, ?_,
    fun _ _ _ => rfl, rfl, g.dep, g.poUnion, g.po, g.origin, ?_, pb, localPo, comp⟩
  · intro n
    simp only [extended, branch, prepend, g.pre]
    split <;> simp only [*, ↓reduceIte]
  · exact ⟨fun n hn w hw => (update _ w).mpr (complete.1 n hn _ (dom hv hw)),
      fun w hw => (update _ w).mpr (complete.2 _ (dom hv hw))⟩

variable {α : ThreadId} {F : Presentation a (extended a α v)}

theorem holds_pre {d e : Event} {P : Model} (h : Derives a α (program a v) d e P)
    (n : Event) {w : World} (hw : a.InDomain w) :
    (P.pre n).Holds w ↔ n = if v = 0 then e else d := by
  cases h with
  | @seq _ _ _ _ B hv suffix seq =>
    have allNames := seq.all_names_iff.mpr (fun _ _ => Iff.rfl)
    rw [allNames n w hw]
    change (Formula.ff.disj ((B.pre n).substReg a.r (.val v))).Holds w ↔ _
    simp only [holds_disj, holds_ff, false_or, update]
    cases suffix with
    | ite _ _ _ rule =>
      rw [rule.pre n _ (dom hv hw)]
      have guard : (Replay.test (.reg a.r)).Holds (w.setReg a.r v) ↔ v ≠ 0 := by
        simp [Replay.test, Formula.Holds, Formula.eval, Expr.eval, World.setReg]
      have arm (j) : ((a.initWrite α j 1).pre n).Holds (w.setReg a.r v) ↔ n = j := by
        change (if n ∈ [j] then Formula.tt else .ff).Holds _ ↔ _
        by_cases eq : n = j <;> simp [eq]
      simp only [holds_disj, holds_conj, holds_neg, guard, arm]
      by_cases z : v = 0 <;> simp [z]

private theorem taut_iff {p : Formula} {q : Prop} (h : ∀ w, a.InDomain w → (p.Holds w ↔ q)) :
    Taut a p ↔ q := by
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  have hw : a.InDomain w := ⟨fun _ => a.zero, fun _ => a.zero, fun _ => a.zero⟩
  exact ⟨fun t => (h w hw).mp (t w hw), fun ok w hw => (h w hw).mpr ok⟩

theorem keep_iff (h : Witness a α v F) (n : Event) : F.Keep n ↔ n = selected v := by
  have simple (j : Event) : Simple (extended a α v) F.merge j ↔ j = 1 ∨ j = 2 := by
    constructor
    · intro s
      have mem : j ∈ [0, 1, 2] := s.1
      simp at mem
      exact mem.resolve_left fun eq => h.compound.2 (eq ▸ s)
    · intro which
      have mem : j ∈ (extended a α v).events := by
        change j ∈ [0, 1, 2]
        simp [which]
      apply F.phantom_simple
      exact ⟨mem, by rw [h.origin j mem]; rcases which with rfl | rfl <;> decide⟩
  have fresh (j) (hj : j = 1 ∨ j = 2) : Taut a ((extended a α v).pre j) ↔ j = selected v := by
    have outside : j ∉ (branch a α v 0 0).events := by
      change j ∉ [0]
      rcases hj with rfl | rfl <;> decide
    rw [h.pre j, ite_eq_right outside]
    exact taut_iff fun _ hw => holds_pre h.replayed j hw
  have chosen : selected v = 1 ∨ selected v = 2 := by unfold selected; split <;> simp
  unfold Presentation.Keep
  rw [simple]
  exact ⟨fun k => (fresh n k.1).mp k.2, fun eq =>
    ⟨eq.symm ▸ chosen, (fresh n (eq.symm ▸ chosen)).mpr eq⟩⟩

theorem bijective (h : Witness a α v F) : Function.Bijective F.origin := by
  refine ⟨fun d e _ => Subtype.ext (((keep_iff h _).mp d.property).trans
    ((keep_iff h _).mp e.property).symm), ?_⟩
  rintro ⟨n, hn, real⟩
  have k := (keep_iff h (selected v)).mpr rfl
  exact ⟨⟨_, k⟩, Subtype.ext ((h.origin _ k.1.1).trans ((h.origin n hn).symm.trans real))⟩

private theorem single_word (P : Pomset.{0} Action) (e : P.E) (only : ∀ d, d = e)
    (lbl : P.label e = Replay.action a α) (word : List Action) :
    P.IsLinearization word ↔ word = [Replay.action a α] := by
  let i : Pomset.Iso P (Pomset.single.{0} (Replay.action a α)) :=
    { toEquiv := ⟨fun _ => PUnit.unit, fun _ => e, fun d => (only d).symm, fun _ => rfl⟩
      lt_iff := fun d f => by rw [only d, only f]; exact iff_of_false id (P.lt_irrefl e)
      label_eq := fun d => by rw [only d]; exact lbl.symm }
  exact ⟨fun lin => (lin.of_iso i).eq_of_single, fun eq =>
    eq.symm ▸ (Pomset.isLinearization_single _).of_iso i.symm⟩

theorem outputs {O : Type*} (h : Witness a α v F) (emit : Action → List O) (out : List O) :
    (∃ word, F.extract.IsLinearization word ∧ word.flatMap emit = out) ↔
      out = emit (Replay.action a α) := by
  obtain ⟨inj, surj⟩ := bijective h
  rw [F.outputs_iff h.complete h.pullback ((F.surjective_iff h.complete).mp surj) inj emit out]
  let e : F.realCore.E := ⟨0, F.compound_real h.compound⟩
  have only (d : F.realCore.E) : d = e :=
    Subtype.ext (d.property.2.symm.trans (h.origin _ d.property.1))
  have lbl : F.realCore.label e = Replay.action a α := rfl
  simp [single_word F.realCore e only lbl, eq_comm]

theorem original_word (a : DraftRead) (α : ThreadId) (v : Value) (word : List Action) :
    (branch a α v 0 0).core.IsLinearization word ↔ word = [Replay.action a α] := by
  let e : (branch a α v 0 0).core.E := ⟨0, List.mem_cons_self ..⟩
  apply single_word _ e _ rfl
  rintro ⟨n, hn⟩
  exact Subtype.ext (List.mem_singleton.mp hn)

-- The else arm still writes 1 when r is initialized to 0.
private theorem zero_value (a : DraftRead) (α : ThreadId) :
    ∃ F : Presentation a (extended a α 0), Witness a α 0 F ∧ F.Keep 2 ∧
      ∃ word, F.extract.IsLinearization word ∧ word.flatMap (fun b => b.val.toList) = [1] := by
  obtain ⟨F, h⟩ := reachable α a.zero
  exact ⟨F, h, (keep_iff h 2).mpr rfl, (outputs h _ _).mpr rfl⟩

-- Hiding the action changes the output, without deleting the retained name.
private theorem one_silent (a : DraftRead) (α : ThreadId) :
    ∃ F : Presentation a (extended a α 1), Witness a α 1 F ∧ F.Keep 1 ∧
      ∃ word, F.extract.IsLinearization word ∧ word.flatMap (fun _ => ([] : List Value)) = [] := by
  obtain ⟨F, h⟩ := reachable α a.one
  exact ⟨F, h, (keep_iff h 1).mpr rfl, (outputs h _ _).mpr rfl⟩

end Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned
