module

public import Silmaril.Semantics.BrookesRA.Infimum.Defs
public import Silmaril.Semantics.BrookesRA.Trace.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

namespace Example73

open BrookesRA.Example73

-- Apart from pointers to time zero, the only edges go from time 5 to 7.
-- Composing any two edges thus ends at zero.
private theorem edge_times : ∀ n ∈ memory, ∀ e ∈ memory, n ≠ e → points n.view e →
    e.time = 0 ∨ n.time = 5 ∧ e.time = 7 := by
  simp +decide [memory, points, Message.time, x0, x5, x7, y0, y5, y7, xy]

private theorem path_times {n e : Message Bool UInt8}
    (h : Relation.TransGen (edge memory) n e) :
    e.time = 0 ∨ n.time = 5 ∧ e.time = 7 := by
  induction h with
  | single step => exact edge_times _ step.1 _ step.2.1 step.2.2.1 step.2.2.2
  | tail _ step ih =>
    rcases edge_times _ step.1 _ step.2.1 step.2.2.1 step.2.2.2 with hz | ⟨h5, _⟩
    · exact .inl hz
    · simp +decide [h5] at ih

theorem wellFormed : WellFormed memory := by
  refine ⟨⟨x0, by simp [memory]⟩, ?_, ?_, ?_, ?_⟩
  · simp +decide [memory, Message.valid, Message.time, x0, x5, x7, y0, y5, y7]
  · simp +decide [memory, Message.apart, Message.time, x0, x5, x7, y0, y5, y7, xy]
  · simp +decide [memory, down, points, Message.time, Pi.le_def, Bool.forall_bool,
      or_and_right, exists_or, x0, x5, x7, y0, y5, y7, xy]
  · intro n h
    rcases path_times h with hz | ⟨h5, h7⟩
    · unfold minimal
      rw [hz]
      simp +decide [memory, Message.time, x0, x5, x7, y0, y5, y7]
    · simp +decide [h5] at h7

theorem children_down : down (xy 5 7) memory ∧ down (xy 7 5) memory :=
  ⟨wellFormed.causal x5 (by simp [memory]), wellFormed.causal y5 (by simp [memory])⟩

theorem infimum : infAt memory (xy 5 7) (xy 7 5) (xy 0 0) := by
  have eligible : ∀ n ∈ memory, n.view ≤ xy 5 7 → n.view ≤ xy 7 5 → n.time = 0 := by
    simp +decide [memory, Message.time, Pi.le_def, Bool.forall_bool, x0, x5, x7, y0, y5, y7, xy]
  refine ⟨wellFormed.causal x0 (by simp [memory]), ?_, ?_, ?_⟩
  · intro l; cases l <;> decide
  · intro l; cases l <;> decide
  · intro d hd ha hb l
    obtain ⟨n, hn, hl, hp, hv⟩ := hd l
    have hz := eligible n hn (hv.trans ha) (hv.trans hb)
    simp [← hl, show d n.loc = 0 from hp.trans hz, xy]

theorem min_not_down :
    (fun l => min (xy 5 7 l) (xy 7 5 l)) = xy 5 5 ∧ ¬ down (xy 5 5) memory := by
  constructor
  · funext l; cases l <;> decide
  · intro hd
    have h := pointed_le wellFormed hd (n := x5) (by simp [memory]) rfl
    exact (by decide : ¬ (7 : ℚ) ≤ 5) (h true)

end Example73

namespace SingleLocation

open BrookesRA.SingleLocation

private theorem original_initial : Initial late.view original := by
  refine ⟨⟨late, by simp [original]⟩, ?_, by simp [original], ?_⟩
  · simp +decide [original, Message.valid, Message.time, late]
  · intro l
    exact ⟨late, ⟨by simp [original], rfl⟩, fun _ h => Finset.mem_singleton.mp h.1⟩

private theorem extended_wellFormed : WellFormed extended := by
  refine ⟨⟨early, by simp [extended]⟩, ?_, ?_, ?_, ?_⟩
  · simp +decide [extended, Message.valid, Message.time, early, late]
  · simp +decide [extended, Message.apart, Message.time, early, late]
  · exact fun n hn _ => ⟨n, hn, rfl, rfl, le_rfl⟩
  · have noEdge : ∀ n ∈ extended, ∀ e ∈ extended, n ≠ e → ¬ points n.view e := by
      simp +decide [extended, points, Message.time, early, late]
    intro n h
    cases h with
    | single step => exact (step.2.2.1 rfl).elim
    | tail _ step => exact (noEdge _ step.1 _ step.2.1 step.2.2.1 step.2.2.2).elim

theorem extension_without_infimum :
    WellFormed original ∧ WellFormed extended ∧ original ⊆ extended ∧
    down late.view original ∧ down early.view extended ∧
    ¬ ∃ c, infAt original late.view early.view c := by
  refine ⟨initial_wellFormed original_initial, extended_wellFormed, by simp [original, extended],
    initial_down original_initial, extended_wellFormed.causal early (by simp [extended]), ?_⟩
  rintro ⟨c, hc, _, hle, _⟩
  obtain ⟨n, hn, _, hp, _⟩ := hc ()
  rw [Finset.mem_singleton.mp hn] at hp
  exact (by decide : ¬ (1 : ℚ) ≤ 0) (hp.ge.trans (hle ()))

private theorem valid_idle {μ : Memory Unit UInt8} {a : View Unit}
    (h : WellFormed μ) (ha : down a μ) : Valid ⟨a, [(μ, μ)], a⟩ := by
  refine ⟨by simp, by simp [h], by simp, ha, ha, le_rfl, ?_⟩
  simp [own]

theorem shuffle_without_infimum :
    ∃ (s t : Frame Unit UInt8) (w : Chronicle Unit UInt8),
      Valid s ∧ Valid t ∧ Brookes.Shuffle s.word t.word w ∧
      w.IsChain (fun p q => p.2 ⊆ q.1) ∧ ¬ ∃ c, infAt (opening w) s.first t.first c := by
  obtain ⟨h, h', sub, ha, hb, bad⟩ := extension_without_infimum
  let s : Frame Unit UInt8 := ⟨late.view, [(original, original)], late.view⟩
  let t : Frame Unit UInt8 := ⟨early.view, [(extended, extended)], early.view⟩
  exact ⟨s, t, s.word ++ t.word, valid_idle h ha, valid_idle h' hb,
    Brookes.Shuffle.append _ _, by simpa [s, t] using sub, bad⟩

end SingleLocation

end Silmaril.Semantics.BrookesRA.Proofs
