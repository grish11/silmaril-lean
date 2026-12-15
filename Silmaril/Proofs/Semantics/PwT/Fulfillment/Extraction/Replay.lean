module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Defs
public import Silmaril.Semantics.PwT.Fulfillment.MCA2.Defs
import Silmaril.Semantics.PwT.Fulfillment.Extraction.Thms
import Silmaril.Semantics.PwT.DraftInit.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Replay

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment
open Silmaril.Semantics.PwT.Fulfillment.Extraction Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay

variable (a : DraftRead) (α : ThreadId) (m : Expr)

private theorem literal (d : Event) : Literal a α d (a.initWrite α d 1) := by
  obtain ⟨es, lbl, pre, pt, term⟩ := a.initWrite_spec α d 1
  refine ⟨(a.initWrite_complete α d 1 a.one).laws, es, lbl, ?_,
    fun D p w _ => pt D p w, fun w _ => term w⟩
  intro w _
  simpa only [holds_conj, holds_tt, true_and] using pre w

private theorem laws {es k} (out : ∀ n ∉ es, k n = .ff) :
    a.LawsOn (result a α es k) := by
  have h := (literal a α 0).laws
  exact ⟨out, h.conj, h.disj, h.mono, fun _ _ _ _ _ _ hp => hp, h.term⟩

theorem label {es k n} (hn : n ∈ (result a α es k).events) :
    (result a α es k).label n = action a α := by
  unfold Model.label
  rw [dite_eq_left hn]
  rfl

private theorem noDep {es k d e} : ¬ (result a α es k).dep d e :=
  fun ⟨_, _, h⟩ => h

private theorem armDep (d i j : Event) : ¬ (a.initWrite α d 1).dep i j := by
  intro h
  obtain ⟨hi, hj, lt⟩ := h
  simp only [(literal a α d).events, List.mem_singleton] at hi hj
  subst i; subst j
  exact (a.initWrite α d 1).core.lt_irrefl _ lt

private theorem ifRule (d e : Event) :
    IfRule a (test m) (branch a α m d e) (a.initWrite α d 1) (a.initWrite α e 1) := by
  have mem (n) : n ∈ (branch a α m d e).events ↔ n = d ∨ n = e := by
    change n ∈ (if d = e then [d] else [d, e]) ↔ _
    by_cases eq : d = e <;> simp [eq]
  have labels (i) (hi : i = d ∨ i = e) (n) (hn : n ∈ (a.initWrite α i 1).events) :
      (branch a α m d e).label n = (a.initWrite α i 1).label n := by
    rw [(literal a α i).events, List.mem_singleton] at hn
    subst n
    exact (label a α ((mem i).mpr hi)).trans (literal a α i).label.symm
  refine ⟨laws a α ?_, ⟨?_, ?_, ?_⟩, ⟨labels d (.inl rfl), labels e (.inr rfl)⟩, ?_, ?_, ?_⟩
  · intro n hn
    have ne := not_or.mp (mt (mem n).mpr hn)
    simp [ne.1, ne.2]
  · intro n
    simp only [mem, (literal a α d).events, (literal a α e).events, List.mem_singleton]
  · exact fun i j => iff_of_false (fun h => noDep a α h.2.2) (armDep a α d i j)
  · exact fun i j => iff_of_false (fun h => noDep a α h.2.2) (armDep a α e i j)
  · intro n w _
    simp only [branch, result, DraftRead.initWrite, DraftRead.withOutside, literalWrites,
      Model.ofNamed, List.mem_singleton, holds_disj, holds_conj, holds_neg]
    split <;> split <;> simp [Classical.em]
  · intro D p w _
    change (writePT a.x (.val 1) .tt p).Holds w ↔
      (choose (test m) (writePT a.x (.val 1) .tt) (writePT a.x (.val 1) .tt) p).Holds w
    by_cases h : (test m).Holds w <;> simp [choose, h]
  · intro w _
    change Formula.tt.Holds w ↔ ((test m).conj .tt |>.disj ((test m).neg.conj .tt)).Holds w
    simp [Classical.em]

private theorem simple (n : Event) :
    Simple (extended a α m) (fun _ => 0) n ↔ n = 1 ∨ n = 2 := by
  change (n ∈ [0, 1, 2] ∧ ∀ d ∈ [0, 1, 2], 0 = n → d = n) ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨rfl | h, hpre⟩
    · exact (Nat.one_ne_zero (hpre 1 (.inr (.inl rfl)) rfl)).elim
    · exact h
  · rintro (rfl | rfl) <;> simp

private def presentation : Presentation a (extended a α m) where
  laws := laws a α (by
    intro n hn
    simp at hn
    simp [branch, result, Model.ofNamed, hn])
  merge := fun _ => 0
  supported := fun _ _ => List.mem_cons_self ..
  idem := fun _ _ => rfl
  label := fun _ hn => (label a α hn).trans (label a α (List.mem_cons_self ..)).symm
  m8b := by
    intro n hn comp w _ _
    change n ∈ [0, 1, 2] at hn
    rw [simple] at comp
    have eq : n = 0 := by simpa [comp] using hn
    subst n
    by_cases h : (test m).Holds w
    · exact ⟨1, by change 1 ∈ [0, 1, 2]; decide, rfl, by decide, h⟩
    · exact ⟨2, by change 2 ∈ [0, 1, 2]; decide, rfl, by decide, (holds_neg ..).mpr h⟩
  po := fun _ _ => False
  simple := fun h => h.elim
  irrefl := fun _ h => h
  trans := fun h _ => h

private theorem witness (input : m = .reg a.r ∨ m = .val 1) :
    Witness a α m (presentation a α m) := by
  have derive (d e) : Derives a α (program a m) d e (branch a α m d e) :=
    .ite input (literal a α d) (literal a α e) (ifRule a α m d e)
  have un : Union (extended a α m) (branch a α m 0 0) (branch a α m 1 2) := by
    refine ⟨?_, fun _ _ => iff_of_false (fun h => noDep a α h.2.2) (noDep a α),
      fun _ _ => iff_of_false (fun h => noDep a α h.2.2) (noDep a α)⟩
    intro n
    change n ∈ [0, 1, 2] ↔ n ∈ [0] ∨ n ∈ [1, 2]
    simp
  refine ⟨derive 0 0, derive 1 2, ?_, ?_, un, ?_, ?_, fun _ _ _ => rfl, rfl,
    fun _ _ => iff_of_false (noDep a α) (noDep a α),
    fun d e => iff_of_false id (not_or.mpr ⟨armDep a α 1 d e, armDep a α 2 d e⟩),
    fun _ _ => iff_of_false id (noDep a α), fun _ _ => rfl⟩
  · refine ⟨(ifRule a α m 0 0).laws, ?_, fun w _ => holds_tt w⟩
    intro n hn w _
    change n ∈ [0] at hn
    rw [List.mem_singleton] at hn
    subst n
    exact holds_tt w
  · change ∀ n ∈ [1, 2], n ∉ [0]
    simp
  · exact ⟨fun n h => (label a α ((un.events n).mpr (.inl h))).trans (label a α h).symm,
      fun n h => (label a α ((un.events n).mpr (.inr h))).trans (label a α h).symm⟩
  · intro n
    change (if n = 0 then _ else _) = if n ∈ [0] then _ else _
    simp only [List.mem_singleton]

theorem reachable (input : m = .reg a.r ∨ m = .val 1) :
    ∃ F : Presentation a (extended a α m), Witness a α m F ∧ F.Complete ∧ F.Pullback ∧
      F.ThreadLocal ∧ F.Compound 0 ∧
      (∀ n, F.Keep n ↔ (n = 1 ∧ Taut a (test m)) ∨ (n = 2 ∧ Taut a (test m).neg)) := by
  let F := presentation a α m
  refine ⟨F, witness a α m input, ⟨?_, fun w _ => holds_tt w⟩,
    fun _ _ _ _ => iff_of_false (noDep a α) (noDep a α), fun h => h.elim,
    ⟨List.mem_cons_self .., ?_⟩, ?_⟩
  · rintro n ⟨_, eq⟩ w _
    change 0 = n at eq
    subst n
    exact holds_tt w
  · exact fun h => (by decide : ¬ (0 = 1 ∨ 0 = 2)) ((simple a α m 0).mp h)
  · intro n
    change Simple (extended a α m) (fun _ => 0) n ∧ _ ↔ _
    rw [simple]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact .inl ⟨rfl, h⟩
      · exact .inr ⟨rfl, h⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨.inl rfl, h⟩
      · exact ⟨.inr rfl, h⟩

private def world (v : Value) : World := ⟨fun _ => v, fun _ => v, fun _ => v, fun _ => false⟩

private theorem dom {v} (hv : v ∈ a.values) : a.InDomain (world v) :=
  ⟨fun _ => hv, fun _ => hv, fun _ => hv⟩

theorem free_register :
    ∃ F : Presentation a (extended a α (.reg a.r)), Witness a α (.reg a.r) F ∧
      F.Complete ∧ F.Pullback ∧ F.ThreadLocal ∧ F.Compound 0 ∧ (∀ n, ¬ F.Keep n) ∧
      ¬ F.Uniform ∧ ¬ Function.Surjective F.origin := by
  obtain ⟨F, w, full, pb, localPo, comp, keep⟩ := reachable a α (.reg a.r) (.inl rfl)
  have none (n) : ¬ F.Keep n := by
    intro h
    rcases (keep n).mp h with ⟨_, yes⟩ | ⟨_, no⟩
    · exact Bool.noConfusion (yes _ (dom a a.zero))
    · exact Bool.noConfusion (no _ (dom a a.one))
  have gap : ¬ F.Uniform := by
    intro u
    obtain ⟨c, ph, _, taut⟩ := u 0 comp
    exact none c ⟨F.phantom_simple ph, taut⟩
  exact ⟨F, w, full, pb, localPo, comp, none, gap, mt (F.surjective_iff full).mp gap⟩

theorem constant_one :
    ∃ F : Presentation a (extended a α (.val 1)), Witness a α (.val 1) F ∧
      F.Complete ∧ F.Compound 0 ∧ (∀ n, F.Keep n ↔ n = 1) ∧ Function.Surjective F.origin := by
  obtain ⟨F, w, full, _, _, comp, keep⟩ := reachable a α (.val 1) (.inr rfl)
  have yes : Taut a (test (.val 1)) := fun _ _ => rfl
  have no : ¬ Taut a (test (.val 1)).neg := fun h => Bool.noConfusion (h _ (dom a a.zero))
  simp only [yes, no, and_true, and_false, or_false] at keep
  refine ⟨F, w, full, comp, keep, ?_⟩
  rintro ⟨n, hn, real⟩
  have h := (keep 1).mpr rfl
  exact ⟨⟨1, h⟩, Subtype.ext ((w.origin 1 h.1.1).trans ((w.origin n hn).symm.trans real))⟩

theorem delay_iff (d e : Event) :
    MCA2.DelayOrder (branch a α m d e) (a.initWrite α d 1) (a.initWrite α e 1) ↔ d = e := by
  have delay : MCA2.delays (action a α) (action a α) = true := by
    simp [MCA2.delays, Action.isWrite, Action.overlaps, action]
  unfold MCA2.DelayOrder
  simp only [(literal a α d).events, (literal a α e).events, List.mem_singleton,
    forall_eq, (literal a α d).label, (literal a α e).label, delay, true_implies]
  exact ⟨fun h => h.resolve_right (noDep a α), Or.inl⟩

theorem stores_rf (P : Model) (stores : ∀ n ∈ P.events, P.label n = action a α) :
    M7 P emptyRF ∧ Covers P emptyRF ∧ (∀ rf, Common P rf → rf = emptyRF) := by
  refine ⟨⟨⟨fun h => h.elim, fun h _ => h.elim, fun h => h.elim, fun h => h.elim⟩,
    fun h => h.elim⟩, ?_, ?_⟩
  · intro n hn read
    rw [stores n hn] at read
    exact Bool.noConfusion read
  · intro rf h
    funext d e
    apply propext
    refine ⟨fun edge => ?_, fun bad => bad.elim⟩
    have matchLabel := h.matching edge
    rw [stores d (h.support edge).1, stores e (h.support edge).2] at matchLabel
    exact Bool.noConfusion matchLabel

-- Instantiate the open statement over a two-value domain without any read names.
private def binary : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := []
  x := ⟨1, by decide⟩
  r := ⟨2, by decide⟩
  mode := .relaxed
  readMode := .inl rfl
  value := fun _ => 0
  inRange := by simp
  guard := fun _ => .ff

private def owner : ThreadId := ⟨2, by decide⟩

private theorem binary_gap : ∃ F : Presentation binary (extended binary owner (.reg binary.r)),
    Witness binary owner (.reg binary.r) F ∧ F.Complete ∧ F.Compound 0 ∧ ¬ F.Uniform := by
  obtain ⟨F, w, full, _, _, comp, _, gap, _⟩ := free_register binary owner
  exact ⟨F, w, full, comp, gap⟩

end Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Replay
