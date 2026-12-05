module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Value
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Iso
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadInitial
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Flushed
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadMemory
public import Silmaril.Semantics.SparcTso.Unbuffer.Thms

/-!
# Theorem 4.4 from its open obligations

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. The candidate order of a linearisation
with a `ζ`-footstep is TSO-consistent with `U(P)`, given a flushed `ω` and the
footprint facts of Lemmas 4.2, 4.3 and the Vc step.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState

universe v w

variable {Loc : Type v} {Val : Type w}

theorem tsoConsistent_of_at {P : TPomset Loc Val} (ω : Balancing P) {Λ : List (Slot P)}
    (hΛ : Lin P Λ) (σ : Loc → Option Val) (hfl : ω.Flushed) (h42 : Lemma42At ω hΛ)
    (h43 : Lemma43At ω) (hc : ReadInitialAt hΛ σ) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) σ where
  irrefl := candOrder_irrefl ω
  trans := candOrder_trans ω
  ordering := axO ω (pos_injective hΛ.1)
  value := axV ω hΛ σ hfl.readComparable h42 h43 hc
  loadOp := axL ω fun _ _ => pos_lt_of_lt hΛ.1
  storeStore := axS ω fun _ _ => pos_lt_of_lt hΛ.1
  fork := axF ω (fun _ _ => pos_lt_of_lt hΛ.1) hfl.fork
  join := axJ ω (fun _ _ => pos_lt_of_lt hΛ.1) hfl.join

variable [DecidableEq Loc]

theorem tsoConsistent_of_tasks (h42 : Task.lemma42 Loc Val) (h43 : Task.lemma43 Loc Val)
    {P : TPomset Loc Val} (ω : Balancing P) (hfl : ω.Flushed)
    {Λ : List (Slot P)} (hΛ : Lin P Λ) {s : Footstep Loc Val} (hs : FP P Λ s)
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => s.1 (.glob x)) :=
  tsoConsistent_of_at ω hΛ _ hfl (h42 P ω Λ hΛ.1 s hs z₁ z₂) (h43 P ω Λ hΛ.1 s hs z₁ z₂)
    (readInitial_holds P Λ hΛ.1 s hs z₁ z₂)

theorem soundness_of (h43 : Task.lemma43 Loc Val) {p : Cmd Loc Val}
    {P : TPomset Loc Val} (hP : P ∈ p.ptso) {Λ : List (Slot P)} (hΛ : Lin P Λ)
    {s : Footstep Loc Val} (hs : FP P Λ s) (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    ∃ ω : Balancing P, ω.Flushed ∧
      TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => s.1 (.glob x)) := by
  obtain ⟨ω, hfl⟩ := ptsoFlushed_holds p P hP (finite_of_gamma hΛ.1)
  exact ⟨ω, hfl, tsoConsistent_of_tasks lemma42_holds h43 ω hfl hΛ hs z₁ z₂⟩

theorem soundness_ppo_of (h43 : Task.lemma43 Loc Val) {p : Cmd Loc Val}
    {P : TPomset Loc Val} (hP : P ∈ p.ptso) {Λ : List (Slot P)} (hΛ : Lin P Λ)
    {s : Footstep Loc Val} (hs : FP P Λ s) (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    ∃ Q ∈ p.ppo, ∃ e : Iso (unbuffer P) Q, ∃ ω : Balancing P,
      TsoConsistent Q (isoOrder e (ω.candOrder hΛ.1.pos)) (fun x => s.1 (.glob x)) := by
  obtain ⟨ω, -, h⟩ := soundness_of h43 hP hΛ hs z₁ z₂
  obtain ⟨Q, hQ, ⟨e⟩⟩ := Cmd.unbuffer_ptso hP
  exact ⟨Q, hQ, e, ω, TsoConsistent.iso e h⟩

end Silmaril.Proofs.Semantics.SparcTso.Soundness
