module

import Silmaril.Semantics.PwT.Fulfillment.Extraction.Thms

/-! A compound write with two phantom representatives. These are
Def. 7.1 models, without a statement replay or RF assumption. -/

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction

private def x : Loc := ⟨1, by decide⟩
private def t : ThreadId := ⟨2, by decide⟩
private def ids : List Event := [0, 1, 2, 3, 4]
private def π (e : Event) := if e = 3 ∨ e = 4 then 1 else e

private def act (e : Event) : Action :=
  if e = 2 then ⟨.load false .relaxed x 1, t⟩ else ⟨.store .plain .relaxed x e, t⟩

private def pre (g : Formula) (e : Event) : Formula :=
  if e = 3 then g else if e = 4 then g.neg else if e ∈ ids then .tt else .ff

private def P (g : Formula) : Model :=
  Model.ofNamed ids (fun e => act (π e)) (fun d e => π d < π e)
    (fun _ => Nat.lt_irrefl _) Nat.lt_trans (pre g) (fun _ p => p) .tt

private theorem laws (a : DraftRead) (g : Formula) : a.LawsOn (P g) := by
  refine ⟨?_, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ h => h⟩
  intro e he
  change e ∉ ids at he
  change pre g e = .ff
  simp [ids] at he
  simp [pre, ids, he]

private theorem supported (e : Event) (h : e ∈ ids) : π e ∈ ids := by
  unfold π; split
  · decide
  · exact h

private theorem idem (e : Event) : π (π e) = π e := by
  unfold π; grind

private theorem simple (g : Formula) (e : Event) : Simple (P g) π e ↔ e ∈ ids ∧ e ≠ 1 := by
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, fun eq => ?_⟩
    subst e
    exact (by decide : 3 ≠ 1) (h 3 (by change 3 ∈ ids; decide) rfl)
  · rintro ⟨he, ne⟩
    refine ⟨he, ?_⟩
    intro d _ eq
    unfold π at eq
    split at eq <;> grind

private theorem label (g : Formula) (e : Event) (he : e ∈ ids) :
    (P g).label e = act (π e) := by
  unfold Model.label
  rw [dite_eq_left (show e ∈ (P g).events from he)]
  rfl

private def F (a : DraftRead) (g : Formula) : Presentation a (P g) where
  laws := laws a g
  merge := π
  supported := supported
  idem := fun e _ => idem e
  label := fun e he => by rw [label g e he, label g _ (supported e he), idem]
  m8b := by
    intro e he comp w _ _
    have eq : e = 1 := by
      by_contra ne
      exact comp ((simple g e).mpr ⟨he, ne⟩)
    subst e
    by_cases h : g.Holds w
    · exact ⟨3, by change 3 ∈ ids; decide, rfl, by decide, h⟩
    · exact ⟨4, by change 4 ∈ ids; decide, rfl, by decide, (holds_neg ..).mpr h⟩
  po := fun d e => Simple (P g) π d ∧ Simple (P g) π e ∧ π d < π e
  simple := fun de => ⟨de.1, de.2.1⟩
  irrefl := fun _ de => Nat.lt_irrefl _ de.2.2
  trans := fun de ef => ⟨de.1, ef.2.1, Nat.lt_trans de.2.2 ef.2.2⟩

variable (a : DraftRead)

private theorem full (g : Formula) : (F a g).Complete := by
  refine ⟨?_, fun w _ => holds_tt w⟩
  rintro e ⟨he, eq⟩ w _
  change π e = e at eq
  change e ∈ ids at he
  change (pre g e).Holds w
  have ne : e ≠ 3 ∧ e ≠ 4 := by unfold π at eq; grind
  simp [pre, he, ne]

private theorem pullback (g : Formula) : (F a g).Pullback := by
  intro d hd e he
  change (P g).dep d e ↔ (P g).dep (π d) (π e)
  have dep (j k) (hj : j ∈ ids) (hk : k ∈ ids) : (P g).dep j k ↔ π j < π k :=
    ⟨fun ⟨_, _, lt⟩ => lt, fun lt => ⟨hj, hk, lt⟩⟩
  rw [dep _ _ hd he, dep _ _ (supported _ hd) (supported _ he), idem, idem]

private theorem locality (g : Formula) : (F a g).ThreadLocal := by
  intro d e de
  obtain ⟨hd, he⟩ := (F a g).simple de
  rw [label g d hd.1, label g e he.1]
  unfold act; split <;> split <;> rfl

-- Both worlds are in every §4.1 domain, which contains 0 and 1.
private def world (v : Value) : World := ⟨fun _ => v, fun _ => v, fun _ => v, fun _ => false⟩
private def reg : Reg := ⟨1, by decide⟩
private def guard (fixed : Bool) : Formula := if fixed then .tt else .eqEE (.reg reg) (.val 0)
private def test (fixed : Bool) (e : Event) := decide (e < 3) || (fixed && e == 3)

private theorem cert (fixed : Bool) :
    ∀ e ∈ (P (guard fixed)).events, test fixed e = true ↔ Taut a ((P (guard fixed)).pre e) := by
  have dom (v) (hv : v ∈ a.values) : a.InDomain (world v) :=
    ⟨fun _ => hv, fun _ => hv, fun _ => hv⟩
  have yes : Taut a .tt := fun w _ => holds_tt w
  have no : ¬ Taut a (guard false) := fun h => Bool.noConfusion (h _ (dom 1 a.one))
  have neg : ¬ Taut a (guard fixed).neg := by
    intro h
    have bad := h _ (dom 0 a.zero)
    cases fixed <;> exact Bool.noConfusion bad
  intro e he
  change e ∈ ids at he
  change test fixed e = true ↔ Taut a (pre (guard fixed) e)
  simp [ids] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true rfl yes
  · exact iff_of_true rfl yes
  · exact iff_of_true rfl yes
  · cases fixed
    · exact iff_of_false (by decide) no
    · exact iff_of_true rfl yes
  · exact iff_of_false (by cases fixed <;> decide) neg

private theorem keep (fixed : Bool) (e : Event) :
    (F a (guard fixed)).Keep e ↔ e ∈ if fixed then [0, 2, 3] else [0, 2] := by
  rw [← Presentation.mem_names _ (test fixed) (cert a fixed)]
  cases fixed <;> rfl

-- M8b gives a different phantom in different worlds. The real write
-- has no extracted representative, even with pullback and ownership.
private theorem missing :
    let f := F a (guard false)
    f.Complete ∧ f.Pullback ∧ f.ThreadLocal ∧ f.Compound 1 ∧ ¬ f.Uniform ∧
      ¬ Function.Surjective f.origin := by
  let f := F a (guard false)
  have comp : f.Compound 1 :=
    ⟨by change 1 ∈ ids; decide, fun h => ((simple _ _).mp h).2 rfl⟩
  have no : ¬ f.Uniform := by
    intro u
    obtain ⟨c, ph, eq, taut⟩ := u 1 comp
    have hc := (keep a false c).mp ⟨f.phantom_simple ph, taut⟩
    change π c = 1 at eq
    simp at hc
    rcases hc with rfl | rfl <;> contradiction
  exact ⟨full a _, pullback a _, locality a _, comp, no, fun onto =>
    no ((f.surjective_iff (full a _)).mp onto)⟩

-- Both paths through discarded name 3 survive in the induced orders.
private theorem mediated :
    let f := F a (guard false)
    ∃ d e : f.extract.E, d.val = 0 ∧ e.val = 2 ∧ ¬ f.Keep 3 ∧
      (P (guard false)).dep 0 3 ∧ (P (guard false)).dep 3 2 ∧
      f.po 0 3 ∧ f.po 3 2 ∧ f.extract.lt d e ∧ f.program.lt d e := by
  let f := F a (guard false)
  let d : f.extract.E := ⟨0, (keep a false 0).mpr (by simp)⟩
  let e : f.extract.E := ⟨2, (keep a false 2).mpr (by simp)⟩
  have sc := (simple (guard false) 3).mpr (by decide)
  have dc : f.po 0 3 := ⟨d.property.1, sc, Nat.zero_lt_one⟩
  have ce : f.po 3 2 := ⟨sc, e.property.1, Nat.lt_succ_self 1⟩
  have dep (i j) (h : f.po i j) : (P (guard false)).dep i j :=
    ⟨h.1.1, h.2.1.1, h.2.2⟩
  exact ⟨d, e, rfl, rfl, by simp [keep], dep _ _ dc, dep _ _ ce, dc, ce,
    (f.paths d e).1.mpr (.tail (.single (dep _ _ dc)) (dep _ _ ce)),
    (f.paths d e).2.mpr (.tail (.single dc) ce)⟩

-- A uniform guard retains name 3 with provenance 1. All dependency
-- linearizations now agree, including the returned load value.
private theorem represented (word : List Action) :
    let f := F a (guard true)
    f.Keep 3 ∧ f.merge 3 = 1 ∧ (f.extract.IsLinearization word ↔ f.realCore.IsLinearization word) := by
  let f := F a (guard true)
  have hc : f.Keep 3 := (keep a true 3).mpr (by simp)
  have unif : f.Uniform := by
    rintro e ⟨he, comp⟩
    have eq : e = 1 := by
      by_contra ne
      exact comp ((simple _ _).mpr ⟨he, ne⟩)
    subst e
    exact ⟨3, ⟨hc.1.1, by change 1 ≠ 3; decide⟩, rfl, hc.2⟩
  have inj : Function.Injective f.origin := by
    intro d e eq
    have hd := (keep a true _).mp d.property
    have he := (keep a true _).mp e.property
    have same : π d.val = π e.val := congrArg Subtype.val eq
    apply Subtype.ext
    simp at hd he
    unfold π at same
    grind
  exact ⟨hc, rfl, f.linearization_iff (full a _) (pullback a _) unif inj word⟩

end Silmaril.Semantics.PwT.Fulfillment.Extraction
