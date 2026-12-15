module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Bounds.Defs
public import Silmaril.Semantics.BrookesRA.Memory.Thms

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Preorder.Finite

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V : Type} {μ ρ σ : Memory L V} {a b c d : View L} {n e : Message L V}

-- A message pointed to by a minimum points back to it. Its pointer at
-- n.loc cannot be earlier by minimality, or later by causal descent.
private theorem points_back (h : WellFormed μ) (hn : n ∈ μ) (hm : minimal μ n)
    (he : e ∈ μ) (hp : points n.view e) : points e.view n := by
  obtain ⟨f, hf, hl, ht, _⟩ := h.causal e he n.loc
  have hle := pointed_le h (h.causal n hn) he hp
  unfold points at ht
  rw [hl] at ht
  exact le_antisymm (hle n.loc) (ht ▸ hm f hf hl)

theorem minimal_of_points (h : WellFormed μ) (hn : n ∈ μ) (hm : minimal μ n)
    (he : e ∈ μ) (hp : points n.view e) : minimal μ e := by
  by_cases eq : n = e
  · exact eq ▸ hm
  · have back : edge μ e n := ⟨he, hn, Ne.symm eq, points_back h hn hm he hp⟩
    exact h.cycles e ((Relation.TransGen.single back).tail ⟨hn, he, eq, hp⟩)

theorem minimal_of_subset [Nontrivial L] (h : WellFormed μ) (hρ : WellFormed ρ)
    (hs : μ ⊆ ρ) (hn : n ∈ μ) (hm : minimal μ n) : minimal ρ n := by
  obtain ⟨l, hl⟩ := exists_ne n.loc
  obtain ⟨e, he, heq, hp, _⟩ := h.causal n hn l
  have hne : e ≠ n := fun eq => hl (heq.symm.trans (congrArg Message.loc eq))
  have step : edge ρ n e := ⟨hs hn, hs he, Ne.symm hne, hp⟩
  exact hρ.cycles n ((Relation.TransGen.single step).tail
    ⟨hs he, hs hn, hne, points_back h hn hm he hp⟩)

private theorem exists_minimal_message (h : WellFormed μ) :
    ∃ n ∈ μ, minimal μ n := by
  obtain ⟨n, hn, hm⟩ := μ.exists_min_image Message.time h.nonempty
  exact ⟨n, hn, fun e he _ => hm e he⟩

private theorem minimal_view_le (h : WellFormed μ) (hn : n ∈ μ) (hm : minimal μ n)
    (ha : down a μ) : n.view ≤ a := by
  intro l
  obtain ⟨e, he, hl, hp, _⟩ := h.causal n hn l
  obtain ⟨f, hf, hl', hp', _⟩ := ha l
  have hle := minimal_of_points h hn hm he hp f hf (hl'.trans hl.symm)
  unfold points at hp hp'
  rw [hl] at hp
  rw [hl'] at hp'
  exact hp.le.trans (hle.trans hp'.ge)

theorem exists_least_down (h : WellFormed μ) :
    ∃ c, down c μ ∧ ∀ d, down d μ → c ≤ d := by
  obtain ⟨n, hn, hm⟩ := exists_minimal_message h
  exact ⟨n.view, h.causal n hn, fun _ hd => minimal_view_le h hn hm hd⟩

-- A downward view is determined by the subset of messages it points to.
theorem finite_down (μ : Memory L V) : {d | down d μ}.Finite := by
  let f (d : View L) := {n ∈ (μ : Set (Message L V)) | points d n}
  refine Set.Finite.of_injOn (f := f) ?_ ?_ μ.finite_toSet.powerset
  · exact fun _ _ _ hn => hn.1
  · intro a ha b _ hab
    funext l
    obtain ⟨n, hn, hl, hp, _⟩ := ha l
    have hb : n ∈ f b := hab ▸ (show n ∈ f a from ⟨hn, hp⟩)
    exact hl ▸ hp.trans hb.2.symm

theorem infAt_unique (hc : infAt μ a b c) (hd : infAt μ a b d) : c = d := by
  obtain ⟨hc, hca, hcb, hcmax⟩ := hc
  obtain ⟨hd, hda, hdb, hdmax⟩ := hd
  exact le_antisymm (hdmax c hc hca hcb) (hcmax d hd hda hdb)

theorem infAt_iff : infAt μ a b c ↔
    down c μ ∧ ∀ d, down d μ → (d ≤ c ↔ d ≤ a ∧ d ≤ b) := by
  constructor
  · rintro ⟨hc, hca, hcb, hg⟩
    exact ⟨hc, fun d hd => ⟨fun h => ⟨h.trans hca, h.trans hcb⟩,
      fun h => hg d hd h.1 h.2⟩⟩
  · rintro ⟨hc, hg⟩
    obtain ⟨hca, hcb⟩ := (hg c hc).mp le_rfl
    exact ⟨hc, hca, hcb, fun d hd ha hb => (hg d hd).mpr ⟨ha, hb⟩⟩

theorem existsUnique_infAt_iff :
    (∃! c, infAt μ a b c) ↔ ∃ d, down d μ ∧ d ≤ a ∧ d ≤ b := by
  constructor
  · rintro ⟨c, ⟨hc, ha, hb, _⟩, _⟩
    exact ⟨c, hc, ha, hb⟩
  · intro hex
    let s := {d | down d μ ∧ d ≤ a ∧ d ≤ b}
    have hs : s.Finite := (finite_down μ).subset (fun _ hd => hd.1)
    obtain ⟨c, ⟨hc, hca, hcb⟩, hmax⟩ := hs.exists_maximal hex
    -- Joining any other lower bound to a maximal one leaves it unchanged.
    have hi : infAt μ a b c := by
      refine ⟨hc, hca, hcb, fun d hd hda hdb => ?_⟩
      have hj : join c d ∈ s :=
        ⟨join_down hc hd, fun l => max_le (hca l) (hda l), fun l => max_le (hcb l) (hdb l)⟩
      have hle := hmax hj (fun l => le_max_left (c l) (d l))
      exact fun l => (le_max_right _ _).trans (hle l)
    exact ⟨c, hi, fun _ hd => infAt_unique hd hi⟩

theorem infAt_iff_isLUB :
    infAt μ a b c ↔ (∃ d, down d μ ∧ d ≤ a ∧ d ≤ b) ∧
      IsLUB {d | down d μ ∧ d ≤ a ∧ d ≤ b} c := by
  have greatest (e : View L) (he : infAt μ a b e) :
      IsGreatest {d | down d μ ∧ d ≤ a ∧ d ≤ b} e := by
    obtain ⟨hd, ha, hb, hg⟩ := he
    exact ⟨⟨hd, ha, hb⟩, fun d h => hg d h.1 h.2.1 h.2.2⟩
  constructor
  · exact fun hc => ⟨⟨c, (greatest c hc).1⟩, (greatest c hc).isLUB⟩
  · rintro ⟨hex, hc⟩
    obtain ⟨e, he, _⟩ := existsUnique_infAt_iff.mpr hex
    exact (greatest e he).isLUB.unique hc ▸ he

theorem existsUnique_infAt (h : WellFormed μ) (ha : down a μ) (hb : down b μ) :
    ∃! c, infAt μ a b c := by
  obtain ⟨d, hd, hle⟩ := exists_least_down h
  exact existsUnique_infAt_iff.mpr ⟨d, hd, hle a ha, hle b hb⟩

theorem existsUnique_infAt_iff_minimal (h : WellFormed μ) (hn : n ∈ μ) (hm : minimal μ n) :
    (∃! c, infAt μ a b c) ↔ n.view ≤ a ∧ n.view ≤ b := by
  rw [existsUnique_infAt_iff]
  constructor
  · rintro ⟨d, hd, ha, hb⟩
    have hle := minimal_view_le h hn hm hd
    exact ⟨hle.trans ha, hle.trans hb⟩
  · exact fun hab => ⟨n.view, h.causal n hn, hab⟩

theorem existsUnique_infAt_of_subsets [Nontrivial L] (h : WellFormed μ)
    (hρ : WellFormed ρ) (hσ : WellFormed σ) (hr : μ ⊆ ρ) (hs : μ ⊆ σ)
    (ha : down a ρ) (hb : down b σ) : ∃! c, infAt μ a b c := by
  obtain ⟨n, hn, hm⟩ := exists_minimal_message h
  exact (existsUnique_infAt_iff_minimal h hn hm).mpr
    ⟨minimal_view_le hρ (hr hn) (minimal_of_subset h hρ hr hn hm) ha,
      minimal_view_le hσ (hs hn) (minimal_of_subset h hσ hs hn hm) hb⟩

end Silmaril.Semantics.BrookesRA.Proofs
