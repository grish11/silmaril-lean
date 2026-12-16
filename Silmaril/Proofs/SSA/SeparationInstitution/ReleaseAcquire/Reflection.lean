module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Contracts

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.ReleaseAcquire
open scoped Pointwise ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {μ : Mode} {names : Finset A} {c : (Std.thr A).Tr X} {P F : Set (Heap A)} {Q : Set (X × Heap A)}

/-- Realization can change a representative's private names. Transfer
the post by composing the two equalities of nominal results. -/
private theorem partial_reflect (hr : Runs .part ∅ c P Q) :
    (Std.model A).Mt.withSched.Triple (run (St.init (Tree.forget c))) P Q := by
  intro h hh g w hj
  let root : A := Classical.arbitrary A
  have hc : Correct root (start root c w) g Q := hr.initial root hh hj
  refine ⟨fun hf => hc.safe ((faults_iff hc.certified.1
    (fun _ _ hd => certified_current (run_certified hc.certified hd))).mpr hf), ?_⟩
  intro B x u he
  obtain ⟨B', y, d, hd, e⟩ := (exits_iff hc.certified (Res.mk B (x, u))).mpr ⟨B, x, u, he, rfl⟩
  obtain ⟨B₁, x₁, h', w₁, e₁, rest⟩ := hc.post B' y d hd
  exact ⟨B₁, x₁, h', w₁, e.trans e₁, rest⟩

/-- Deadlock is not recorded by the observation function. Transport
the separate stuck-state test through the realizing permutation. -/
private theorem stuck_smul (π : FinPerm A) {u : Scheduler A X} {w : Heap A}
    (hs : (Std.model A).Mt.PoolStuck u w) :
    (Std.model A).Mt.PoolStuck (π • u) (π • w) := by
  rcases hs with ⟨hn, hd⟩ | ⟨i, k, v, κ, ht, hb⟩
  · left
    constructor
    · rintro ⟨x, hx⟩
      exact hn ⟨π⁻¹ • x, St.done_smul.mp (by rwa [smul_inv_smul])⟩
    · intro i hi
      exact hd (π⁻¹ • i) (St.enabled_smul.mp (by rwa [smul_inv_smul]))
  · right
    refine ⟨π • i, k, π • v, fun b => π • κ (π⁻¹ • b), ?_, ?_⟩
    · rw [St.smul_tree, ht, Option.map_some]
      exact congrArg some (Tree.smul_node_mk (S := thrSig A (Std.model A).sig) π (.inl k) v κ)
    · by_contra hn
      have h := Machine.step_smul_ne_empty Std.mt_equivariant π⁻¹ hn
      rw [inv_smul_smul, inv_smul_smul, hb] at h
      exact h rfl

theorem reflect (hr : Runs μ ∅ c P Q) : Standard μ c P Q := by
  apply (Native.runs_iff ..).mpr
  cases μ
  · exact partial_reflect hr
  · refine ⟨partial_reflect hr.forget, ?_⟩
    intro h hh g w hj
    let root : A := Classical.arbitrary A
    have ht : Total root (start root c w) g Q := hr.initial root hh hj
    refine ⟨fun hd => ht.finite ((diverges_iff ht.certified).mpr hd), ?_⟩
    intro hb
    obtain ⟨u, w', hreach, hs⟩ := Machine.poolDeadlocks_of_blocked Std.mt_equivariant hb
    obtain ⟨B, d, hd, π, hu, hw⟩ := reaches_realize (root := root) ht.certified.1 hreach
    exact ht.unblocked B d hd (hu ▸ hw ▸ stuck_smul π hs)

theorem certified_frame (hc : CertifiedOn names c P) : CertifiedOn names c (star P F) := by
  rintro ⟨root, m, g⟩ _ ⟨h, f, hp, _, hj⟩ ⟨hn, hw, hwhole, hv⟩
  obtain ⟨g', _, hj'⟩ := join_assoc hj hwhole
  refine hc ⟨root, m, g'⟩ h hp ⟨hn, hw, hj', ?_⟩
  intro x hx
  exact hv x (by rw [Heap.join_dom hj]; exact Finset.mem_union_left _ hx)

end Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire
