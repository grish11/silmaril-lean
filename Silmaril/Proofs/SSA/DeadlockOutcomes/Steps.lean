module

public import Silmaril.SSA.DeadlockOutcomes.Defs

/-! One-step expansion of the four observations on Neel Krishnaswami's pool. -/

public section

universe u

namespace SSA.DeadlockOutcomes.Proofs

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸} {a : Outcome (Res 𝔸 (X × W))}

theorem restrict_empty : restrict ∅ a = a := by
  cases a with
  | exit r =>
    induction r using Res.ind
    rw [restrict, Res.nu_mk, Finset.empty_union]
  | diverge | deadlock | fault => rfl

/-- A step prefixes any run, including an infinite one. -/
theorem prepend (hs : M.PoolStep σ w B σ' w') (ha : a ∈ pool M σ' w') :
    restrict B a ∈ pool M σ w := by
  cases a with
  | exit r =>
    obtain ⟨_, _, _, ht, rfl⟩ := ha
    exact ⟨_, _, _, .step hs ht, rfl⟩
  | diverge =>
    obtain ⟨D, h, hd⟩ := ha
    refine ⟨fun s v => (s = σ ∧ v = w) ∨ D s v, .inl ⟨rfl, rfl⟩, ?_⟩
    rintro s v (⟨rfl, rfl⟩ | hv)
    · exact .inr ⟨_, _, _, hs, .inr h⟩
    rcases hd s v hv with hb | ⟨_, _, _, ht, hn⟩
    · exact .inl hb
    · exact .inr ⟨_, _, _, ht, .inr hn⟩
  | deadlock | fault =>
    obtain ⟨_, _, hr, hz⟩ := ha
    exact ⟨_, _, .step hs hr, hz⟩

/-- Expansion is valid without equivariance. Divergence uses a greatest fixed point. -/
theorem pool_unfold :
    a ∈ pool M σ w ↔ a ∈ here M σ w ∨
      ∃ B σ' w' b, M.PoolStep σ w B σ' w' ∧ b ∈ pool M σ' w' ∧ a = restrict B b := by
  constructor
  · intro h
    cases a with
    | exit r =>
      obtain ⟨_, _, _, hr, rfl⟩ := h
      cases hr with
      | done hx => exact .inl ⟨_, hx, rfl⟩
      | step hs ht => exact .inr ⟨_, _, _, .exit _, hs, ⟨_, _, _, ht, rfl⟩, rfl⟩
    | diverge =>
      obtain ⟨D, h, hd⟩ := h
      rcases hd _ _ h with hb | ⟨_, _, _, hs, hn⟩
      · exact .inl hb
      · exact .inr ⟨_, _, _, .diverge, hs, ⟨D, hn, hd⟩, rfl⟩
    | deadlock =>
      obtain ⟨_, _, hr, hz⟩ := h
      cases hr with
      | refl => exact .inl hz
      | step hs ht => exact .inr ⟨_, _, _, .deadlock, hs, ⟨_, _, ht, hz⟩, rfl⟩
    | fault =>
      obtain ⟨_, _, hr, hz⟩ := h
      cases hr with
      | refl => exact .inl hz
      | step hs ht => exact .inr ⟨_, _, _, .fault, hs, ⟨_, _, ht, hz⟩, rfl⟩
  · rintro (h | ⟨_, _, _, _, hs, ht, rfl⟩)
    · cases a with
      | exit r =>
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨∅, x, w, .done hx, rfl⟩
      | diverge =>
        exact ⟨fun s _ => ∃ i, s.tree i = some ⊥, h, fun _ _ ht => .inl ht⟩
      | deadlock | fault => exact ⟨_, _, .refl _ _, h⟩
    · exact prepend hs ht

end SSA.DeadlockOutcomes.Proofs
