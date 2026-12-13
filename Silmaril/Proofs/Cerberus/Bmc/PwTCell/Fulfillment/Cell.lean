module

public import Silmaril.Cerberus.Bmc.PwTCell.Fulfillment.Defs
public import Silmaril.Cerberus.Bmc.PwTCell.Thms
public import Silmaril.Semantics.PwT.Fulfillment.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.PwTCell

open Silmaril.Cerberus.Bmc.PwTCell Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment

theorem initial_dep (i v r : Byte) (d e : Event) :
    (withInitial i v r).dep d e ↔ (d = 2 ∧ (e = 0 ∨ e = 1)) ∨ (d = 0 ∧ e = 1) := by
  change (∃ (_ : d ∈ [2, 0, 1]) (_ : e ∈ [2, 0, 1]), rank d < rank e) ↔ _
  simp [rank]
  grind

theorem initial_projects (i v r : Byte) : Projects (withInitial i v r) (result v r) := by
  constructor
  · exact fun _ h => List.mem_cons_of_mem _ h
  · intro e he
    change e ∈ [0, 1] at he
    simp at he
    rcases he with rfl | rfl <;> rfl
  · intro d hd e he
    change d ∈ [0, 1] at hd
    change e ∈ [0, 1] at he
    rw [initial_dep, dep_iff_po]
    change _ ↔ (d, e) ∈ [(0, 1)]
    simp at *
    grind

theorem initial_complete (i v r : Byte) : (withInitial i v r).Complete := by
  let P := result v r
  let Q := withInitial i v r
  have h := result_complete v r
  have pr := initial_projects i v r
  have pre : ∀ e, (P.pre e).Tautology := by
    intro e
    by_cases he : e ∈ P.events
    · exact h.pre e he
    · exact fun w => (h.wf.outside e he w).mpr (holds_tt w)
  refine ⟨?_, fun e _ => pre e, h.term⟩
  refine ⟨⟨h.wf.family.pt, ?_⟩, reflects_in (A := P) (P := Q) h.wf pr.sub pr.label, ?_, ?_, ?_⟩
  · exact fun C D incl => h.wf.family.mono C D (fun e ce he => incl e ce (pr.sub e he))
  · exact fun e he => h.wf.external e (fun hp => he (pr.sub e hp))
  · exact fun w hw => h.wf.family.mono P.support Q.support (fun e he _ => pr.sub e he)
      .tt w (h.wf.term w hw)
  · exact fun e he => h.wf.outside e (fun hp => he (pr.sub e hp))

private theorem match_iff (v r : Byte) : (store v).matchesRead (load r) = true ↔ r = v := by
  change (true && (some v.val == some r.val)) = true ↔ r = v
  simp only [Bool.true_and, beq_iff_eq, Option.some.injEq, Fin.ext_iff]
  exact eq_comm

/-- Both carriers have the same external blocker for the sole read. -/
private theorem cell_source {P : Model} {v r : Byte} (w : P.label 0 = store v)
    (l : P.label 1 = load r) (ext : External P 0 1) (d : Event) :
    Source P d 1 ↔ d = 0 ∧ r = v := by
  have block : (P.label 0).blocks (P.label 1) = true := by rw [w, l]; rfl
  constructor
  · rintro ⟨m, h⟩
    have eq := external_unique h ext (Bool.and_eq_true_iff.mp m).1 block
    rw [eq, w, l, match_iff] at m
    exact ⟨eq, m⟩
  · rintro ⟨rfl, eq⟩
    exact ⟨by rw [w, l, match_iff]; exact eq, ext⟩

private theorem initial_external (i v r : Byte) : External (withInitial i v r) 0 1 := by
  constructor
  · exact (initial_dep ..).mpr (.inr ⟨rfl, rfl⟩)
  · intro c hc _
    change c ∈ [2, 0, 1] at hc
    simp at hc
    rcases hc with rfl | rfl | rfl
    · left; right
      exact (initial_dep ..).mpr (.inl ⟨rfl, .inl rfl⟩)
    · exact .inl (.inl rfl)
    · exact .inr (.inl rfl)

private theorem vertices (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega

open Silmaril.Cerberus.Bmc.PreexecCat in
theorem selected_rf (i v r : Byte) (k a b : Fin 3) :
    selected k (actionId pre a) (actionId pre b) ↔ (candidate i v r k).witness.rf a b = true := by
  change (actionId pre a = actionId pre k ∧ actionId pre b = 1) ↔
    (candidate 0 0 0 k).witness.rf a b = true
  rcases vertices b with rfl | rfl | rfl <;>
    rcases vertices a with rfl | rfl | rfl <;>
    rcases vertices k with rfl | rfl | rfl <;> decide

theorem selected_iff (i v r : Byte) (k : Fin 3) :
    Complete (withInitial i v r) (selected k) ↔ k = 1 ∧ r = v := by
  let d := Silmaril.Cerberus.Bmc.PreexecCat.actionId pre k
  have name : d = 0 ↔ k = 1 := by
    rcases vertices k with rfl | rfl | rfl <;> decide
  rw [← name, ← cell_source (v := v) (r := r) rfl rfl (initial_external i v r)]
  constructor
  · exact fun h => m7_iff.mp h.edges _ _ ⟨rfl, rfl⟩
  · intro src
    refine ⟨initial_complete i v r, m7_iff.mpr ?_, ?_⟩
    · rintro _ _ ⟨rfl, rfl⟩; exact src
    · intro e he read
      change e ∈ [2, 0, 1] at he
      simp at he
      rcases he with rfl | rfl | rfl
      · exact Bool.noConfusion read
      · exact Bool.noConfusion read
      · exact ⟨d, rfl, rfl⟩

theorem result_fulfilled_iff (v r : Byte) :
    (∃ rf, Complete (result v r) rf) ↔ r = v := by
  have ext : External (result v r) 0 1 := by
    refine ⟨(dep_iff_po ..).mpr (by change (0, 1) ∈ [(0, 1)]; decide), ?_⟩
    intro c hc _
    change c ∈ [0, 1] at hc
    simp at hc
    rcases hc with rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inr (.inl rfl)
  have src := cell_source (v := v) (r := r) rfl rfl ext
  rw [exists_complete_iff]
  constructor
  · rintro ⟨_, cover⟩
    obtain ⟨d, hd⟩ := cover 1 (dep_support _ ext.1).2 rfl
    exact ((src d).mp hd).2
  · intro eq
    refine ⟨result_complete v r, ?_⟩
    intro e he read
    change e ∈ [0, 1] at he
    simp at he
    rcases he with rfl | rfl
    · exact Bool.noConfusion read
    · exact ⟨0, (src 0).mpr ⟨rfl, eq⟩⟩

end Silmaril.Proofs.Cerberus.Bmc.PwTCell
