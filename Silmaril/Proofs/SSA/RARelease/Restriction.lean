module

public import Silmaril.Proofs.SSA.RARelease.Test

/-! Global testing can choose the clock separately in each memory. Keep
only messages whose entire published view is below the implementation's
pre-release view. This remains a well-formed, causally closed memory. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RADKL

variable {n : ℕ} {V X : Type} {μ θ : Mem n V} {a b d : View n}

private noncomputable def cut (μ : Mem n V) (b : View n) : Mem n V :=
  letI := Classical.propDecidable
  μ.filter (fun m => m.view ≤ b)

private theorem keep {m : Msg n V} : m ∈ cut μ b ↔ m ∈ μ ∧ m.view ≤ b := by
  classical
  simp [cut]

private theorem down_cut (ha : Down μ a) (le : a ≤ b) : Down (cut μ b) a := by
  intro i
  obtain ⟨m, hit, key, time, low⟩ := ha i
  exact ⟨m, keep.mpr ⟨hit, low.trans le⟩, key, time, low⟩

private theorem valid_cut (hm : ValidMem μ) (hb : Down μ b) : ValidMem (cut μ b) := by
  have sub : cut μ b ⊆ μ := fun _ h => (keep.mp h).1
  have edge {e f} (h : Edge (cut μ b) e f) : Edge μ e f :=
    ⟨sub h.1, sub h.2.1, h.2.2⟩
  have path {e f} (h : Relation.TransGen (Edge (cut μ b)) e f) :
      Relation.TransGen (Edge μ) e f := by
    induction h with
    | single e => exact .single (edge e)
    | tail _ e ih => exact .tail ih (edge e)
  obtain ⟨m, _⟩ := hm.inhabited
  obtain ⟨l, hit, _⟩ := down_cut hb le_rfl m.loc
  exact ⟨⟨l, hit⟩, fun _ h => hm.segment _ (sub h),
    fun _ h _ h' => hm.apart _ (sub h) _ (sub h'),
    fun _ h => down_cut (hm.causal _ (sub h)) (keep.mp h).2,
    fun _ cycle _ h => hm.minimal _ (path cycle) _ (sub h)⟩

private theorem cut_run {p : Code n V X} {r} (ev : Eval μ p a b r) :
    a ≤ b ∧ Eval (cut μ b) p a b r := by
  induction ev with
  | ret => exact ⟨le_rfl, .ret⟩
  | ask m hit key can _ ih =>
    exact ⟨le_sup_left.trans ih.1,
      .ask m (keep.mpr ⟨hit, le_sup_right.trans ih.1⟩) key can ih.2⟩

private theorem extend {p : Code n V X} {r} (ev : Eval θ p a d r) (eq : θ = cut μ b)
    (ha : a ≤ b) : Eval μ p a d r ∧ d ≤ b := by
  induction ev with
  | ret => exact ⟨.ret, ha⟩
  | ask m hit key can _ ih =>
    obtain ⟨mem, low⟩ := keep.mp (eq ▸ hit)
    obtain ⟨run, le⟩ := ih (sup_le ha low)
    exact ⟨.ask m mem key can run, le⟩

variable [Nominal ℕ V] [Nominal ℕ X] [Finite V] [Finite X] {p q : Program n V X}

theorem one_packing_iff : (raW ℕ V).Refines (compile p) (compile q) (compatible n V) ↔
    ∀ μ a, ValidMem μ → Down μ a → ∃ c h, Represents (n := n) c μ a h ∧
      (raW ℕ V).RefAt (compile p) (compile q) h := by
  constructor
  · intro ref μ a hm ha
    obtain ⟨h, rep⟩ := represents_exists hm ha (ranks_rank μ)
    exact ⟨_, h, rep, ref h ⟨_, _, _, rep⟩ _ _ (SepAlg.join_emp h)⟩
  · intro all
    apply refines_iff.mpr
    intro μ a b z hm ha ev
    obtain ⟨le, small⟩ := cut_run ev
    have valid := ((trace_iff (xs := [])).mp (sound ev hm ha)).1
    have hb : Down μ b := by simpa using valid.last
    obtain ⟨c, h, rep, ref⟩ := all _ _ (valid_cut hm hb) (down_cut ha le)
    obtain ⟨k, _, rb, same⟩ := RADKL.realize rep small
    obtain ⟨es, l, ops, batch⟩ := can_emit (owns rb) z.writes
    have hit : Output p c (cut μ b) a h z.result l :=
      ⟨b, es, k, by rwa [ops], rb, same, batch⟩
    obtain ⟨d, fs, u, run, rd, same', batch'⟩ := (refAt_iff rep).mp ref _ _ hit
    have eq := unique batch batch' (overlap same same')
    subst fs
    rw [ops] at run
    obtain ⟨big, low⟩ := extend run rfl le
    exact ⟨d, big, ops ▸ forced rb rd batch batch' (.inl low)⟩

end SSA.RARelease.Proofs
