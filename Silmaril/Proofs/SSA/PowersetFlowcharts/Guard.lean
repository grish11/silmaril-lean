module

public import Silmaril.SSA.PowersetFlowcharts.Guard.Defs

public section

namespace Silmaril.SSA.PowersetFlowcharts.Guard.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H]

theorem entry_iff (K : Contract H Unit) (w : H) :
    w ∈ entry K ↔ w = emp ∧ ∃ i, emp ∈ K.pre i ∧ K.post i () ⊆ {emp} := by
  simp only [entry, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨rfl, i, hi, h⟩
    exact ⟨rfl, i, hi, fun v hv => h v hv v (join_comm (join_emp v))⟩
  · rintro ⟨rfl, i, hi, h⟩
    refine ⟨rfl, i, hi, fun v hv u j => ?_⟩
    rw [join_func j (join_comm (join_emp v))]
    exact h hv

theorem entry_keep (G : Type) : entry (keep (H := H) G) = ⋃ _ : G, {emp} := by
  ext w
  simp only [entry_iff, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun ⟨e, i, _⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨e, i, rfl, fun _ h => h⟩⟩

variable (D : HeapTheory.Data) [DecidableEq D.Loc]
  (K : Contract D.State Unit) (c : Beh D.State Unit)

theorem valid_iff : (spec D K c).Valid ↔ ∀ i, Triple (K.pre i) c (K.post i) := by
  refine ⟨fun h => h none (), fun h f => ?_⟩
  cases f with
  | none => exact fun _ => h
  | some k => exact HeapTheory.valid D k

theorem run_once : (spec D K c).run (once D) .unit .unit = c := seq_ret c

theorem run_twice : (spec D K c).run (twice D) .unit .unit = seq c (fun _ => c) := by
  change seq c (fun _ => seq c ret) = _
  rw [seq_ret]

theorem equivalent (ok : (spec D K c).Valid) :
    (spec D K c).Equivalent (once D) (twice D) (fun _ _ => entry K) (fun _ _ => {emp}) := by
  rintro ⟨⟩ ⟨⟩
  rw [run_once, run_twice]
  rcases (entry K).eq_empty_or_nonempty with e | ⟨w, hw⟩
  · rw [e]
    exact ⟨Set.empty_subset _, Set.empty_subset _, fun _ h => h.elim⟩
  obtain ⟨_, i, hi, hp⟩ := (entry_iff K w).mp hw
  have ht : Triple {emp} c (fun _ => {emp}) :=
    triple_mono ((valid_iff D K c).mp ok i) (Set.singleton_subset_iff.mpr hi) (fun _ => hp)
  rw [UnitAction.repeat_eq c ht]
  have he : Triple (entry K) c (fun _ => {emp}) := fun _ h => ht h.1
  exact ⟨he, he, fun _ _ _ _ _ => rfl⟩

private theorem call {Γ : Ctx (sig D)} {r : Reg (sig D) (.unit :: Γ) (.arr .unit)}
    {γ : (spec D K c).Env Γ} (i : K.Ghost) (hi : emp ∈ K.pre i) (hp : K.post i () ⊆ {emp})
    (h : (spec D K c).Der true r (γ, ()) .unit {emp} (fun _ => {emp})) :
    (spec D K c).Der true (.op none .unit r) γ .unit {emp} (fun _ => {emp}) := by
  have next : ∀ y, (spec D K c).Der true r (γ, y) .unit (star (K.post i y) {emp})
      (fun _ => {emp}) := by
    intro y
    rw [star_emp]
    exact .conseq h hp le_rfl
  have step : (spec D K c).Der true (.op none .unit r) γ .unit (star (K.pre i) {emp})
      (fun _ => {emp}) := Spec.Der.op (C := spec D K c) (f := none) (v := .unit) i {emp} next
  rw [star_emp] at step
  exact .conseq step (Set.singleton_subset_iff.mpr hi) le_rfl

private theorem typed :
    (spec D K c).Typed (once D) (fun _ _ => entry K) (fun _ _ => {emp}) ∧
      (spec D K c).Typed (twice D) (fun _ _ => entry K) (fun _ _ => {emp}) := by
  have done {Γ} (γ : (spec D K c).Env Γ) : (spec D K c).Der true
      (.app .stoup .unit : Reg (sig D) Γ (.arr .unit)) γ .unit {emp} (fun _ => {emp}) :=
    .app (.stoup (C := spec D K c) (Q := fun _ => {emp}))
  constructor <;> rintro ⟨⟩ ⟨⟩ <;> apply Spec.Der.cover <;> intro w hw <;>
    obtain ⟨rfl, i, hi, hp⟩ := (entry_iff K w).mp hw
  · exact call D K c i hi hp (done _)
  · exact call D K c i hi hp (call D K c i hi hp (done _))

private noncomputable def ghosts : PowersetNormal.Ghosts (spec D K c) where
  sort
    | none => K.Ghost
    | some k => (PowersetNormal.heapGhosts D).sort k
  atInput
    | none, _ => Equiv.refl _
    | some k, a => (PowersetNormal.heapGhosts D).atInput k a

open PowersetC1.Finite in
theorem finite_typings :
    Typing (spec D K c) (I := Unit) (once D) (fun _ _ _ => entry K) (fun _ _ _ => {emp}) ∧
    Typing (spec D K c) (I := Unit) (twice D) (fun _ _ _ => entry K) (fun _ _ _ => {emp}) :=
  ⟨(PowersetNormal.finite_iff_pointwise (ghosts D K c)).mpr (fun _ => (typed D K c).1),
   (PowersetNormal.finite_iff_pointwise (ghosts D K c)).mpr (fun _ => (typed D K c).2)⟩

end Silmaril.SSA.PowersetFlowcharts.Guard.Proofs
