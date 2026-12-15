module

public import Silmaril.Semantics.SparcTso.Observation.Defs
import Silmaril.Semantics.Pomset.Core.Thms
import Silmaril.Semantics.SparcTso.Buffered.Thms
import Silmaril.Semantics.SparcTso.Execution.Thms
import Silmaril.Semantics.SparcTso.PhasedTso.Thms
import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms
import Silmaril.Semantics.SparcTso.Unbuffer.Thms

public section

namespace Silmaril.Proofs.Semantics.SparcTso.Observation

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset Phased
universe v w
variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem single_iff (D : Set (TPomset Loc Val)) (σ τ : BState Loc Val) :
    (∃ P ∈ D, (σ, τ) ∈ Exec P) ↔ ∃ Q, single (σ, Q, τ) ∈ chainsFrom D σ := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨hs, hi⟩ := tso_single h
    exact ⟨P, hs, P, hP, hi⟩
  · rintro ⟨Q, hs, P, hP, ⟨i⟩⟩
    have hv := PhasedSeq.validPhase Exec BState.upd hs PUnit.unit
    refine ⟨P, hP, ?_⟩
    rw [← Exec.iso ((projSingle (σ, Q, τ)).symm.trans i)]
    exact hv.2

/-- A stream of finite phases projects to the full ω-sequence. -/
private def projStream (t : ℕ → Triple Loc Val (BState Loc Val))
    (hf : ∀ n, Finite (t n).2.1.E) :
    Iso (proj (ofStream t)) (omegaSeq fun n => (t n).2.1) where
  toEquiv :=
    { toFun := fun ⟨i, e⟩ => ⟨⟨i.down, e⟩, fun m _ => hf m⟩
      invFun := fun ⟨⟨n, e⟩, _⟩ => ⟨⟨n⟩, e⟩
      left_inv := by rintro ⟨⟨i⟩, e⟩; rfl
      right_inv := by rintro ⟨⟨i, e⟩, h⟩; rfl }
  lt_iff := by
    rintro ⟨⟨i⟩, a⟩ ⟨⟨j⟩, b⟩
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · change i = j at h
        subst j
        exact Or.inr ⟨rfl, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h
      · have hij : i = j := congrArg ULift.down h
        subst j
        exact Or.inr ⟨rfl, h'⟩
  label_eq := by rintro ⟨⟨i⟩, e⟩; rfl

-- Both command languages have the same while clause.
abbrev Body (Loc : Type v) (Val : Type w) :=
  Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)

abbrev loop (b : BExp Loc Val) (C : Body Loc Val) : Body Loc Val :=
  fun L => (⋃ n, unrollTso b C n L) ∪ unrollOmegaTso b C L

theorem while_stream {b : BExp Loc Val} {C : Body Loc Val}
    {B K : ℕ → TPomset Loc Val} {Ls Ms : ℕ → Buf Loc Val} {s : ℕ → BState Loc Val}
    (h₀ : Ls 0 = []) (hb : ∀ n, (B n, Ms n) ∈ b.ptAt true (Ls n))
    (hc : ∀ n, (K n, Ls (n + 1)) ∈ C (Ms n))
    (he : ∀ n, (s n, s (n + 1)) ∈ Exec (seq (B n) (K n))) :
    ofStream (fun n => (s n, seq (B n) (K n), s (n + 1))) ∈
      chainsFrom {P | (P, []) ∈ flushAroundCmd (loop b C) []} (s 0) := by
  let t := fun n => (s n, seq (B n) (K n), s (n + 1))
  have ht : Chain Exec BState.upd (s 0) t :=
    ⟨rfl, fun n => ⟨⟨Exec.finite_events (he n), he n⟩, (Exec.upd_snd (he n)).symm⟩⟩
  have hω : (omegaSeq (fun n => seq (B n) (K n)), []) ∈ loop b C [] :=
    Or.inr ⟨Ls, Ms, B, K, h₀, hb, hc, rfl⟩
  obtain ⟨P, hP, ⟨i⟩⟩ := exists_flushAroundCmd_of_pb _ hω
  exact ⟨Or.inr ⟨t, ht, ⟨Iso.refl _⟩⟩, P, hP,
    ⟨(projStream t (fun n => Exec.finite_events (he n))).trans i.symm⟩⟩

theorem finite_unroll (b : BExp Loc Val) (C : Body Loc Val)
    {P : TPomset Loc Val} {L L' : Buf Loc Val} (hf : Finite P.E) :
    (P, L') ∈ flushAroundCmd (loop b C) L ↔
      ∃ n, (P, L') ∈ flushAroundCmd (unrollTso b C n) L := by
  constructor
  · intro h
    obtain ⟨A, B, Q, M, N, hL, hQ, hM, rfl⟩ := mem_flushAroundCmd.mp h
    rcases hQ with hQ | hQ
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hQ
      exact ⟨n, mem_flushAroundCmd.mpr ⟨A, B, Q, M, N, hL, hn, hM, rfl⟩⟩
    · have hleft := ((finite_seq_iff _ _).mp hf).1
      exact (not_finite_unrollOmegaTso b hQ ((finite_seq_iff _ _).mp hleft).2).elim
  · rintro ⟨n, h⟩
    obtain ⟨A, B, Q, M, N, hL, hQ, hM, rfl⟩ := mem_flushAroundCmd.mp h
    exact mem_flushAroundCmd.mpr ⟨A, B, Q, M, N, hL, Or.inl (Set.mem_iUnion.mpr ⟨n, hQ⟩),
      hM, rfl⟩

private theorem unroll_true (C : Body Loc Val) (n : ℕ) (L : Buf Loc Val)
    (q : TPomset Loc Val × Buf Loc Val) : q ∉ unrollTso (.lit true) C n L := by
  induction n generalizing L q with
  | zero =>
    intro h
    obtain ⟨_, _, _, _, _, _, h, _⟩ := mem_flushAround.mp h
    have := congrArg (fun t => t.2.1) h
    cases this
  | succ n ih =>
    rintro ⟨_, _, _, _, _, hn, _⟩
    exact ih _ _ hn

theorem while_true (C : Body Loc Val) :
    {r | ∃ P, (P, []) ∈ flushAroundCmd (loop (.lit true) C) [] ∧ r ∈ Exec P} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro r ⟨P, hP, h⟩
  obtain ⟨n, hn⟩ := (finite_unroll _ _ (Exec.finite_events h)).mp hP
  obtain ⟨_, _, _, _, _, _, hq, _⟩ := mem_flushAroundCmd.mp hn
  exact unroll_true C n _ _ hq

private theorem skip_exec (σ : BState Loc Val) (hf : σ.Finite) :
    (σ, σ) ∈ Exec (single.{0} .skip) := by
  have hz : (BState.empty : BState Loc Val).Zeta := fun _ _ h => by cases h
  refine ⟨hf, [.inl .unit], ?_, (BState.empty, BState.empty), ⟨unit_mem_skip, hz, hz⟩,
    (fun _ _ h => by cases h), ?_⟩
  · exact lin_of_pairwise (P := single.{0} .skip) [.unit] (List.nodup_singleton _)
      (fun _ => List.mem_singleton.mpr rfl) (List.pairwise_singleton _ _)
  · funext l
    simp [BState.upd, BState.union, BState.sdiff, BState.empty]

private theorem guard_exec (t : Bool) (σ : BState Loc Val) (hf : σ.Finite) :
    ∃ B, (B, []) ∈ (BExp.lit t).ptAt t [] ∧ (σ, σ) ∈ Exec B := by
  obtain ⟨B, hB, ⟨i⟩⟩ := exists_flushAround_of_pb (BExp.lit t : BExp Loc Val).pb
    (L := []) (P := single .skip) (a := t) (L' := []) rfl
  exact ⟨B, hB, (Exec.iso i).symm ▸ skip_exec σ hf⟩

theorem while_false (c : Cmd Loc Val) (σ : BState Loc Val) (hf : σ.Finite) :
    (σ, σ) ∈ (Cmd.whileDo (.lit false) c).exec := by
  obtain ⟨B, hB, he⟩ := guard_exec false σ hf
  have h : (B, []) ∈ (Cmd.whileDo (.lit false) c).pb [] :=
    Or.inl (Set.mem_iUnion.mpr ⟨0, hB⟩)
  obtain ⟨P, hP, ⟨i⟩⟩ := exists_flushAroundCmd_of_pb _ h
  exact ⟨P, hP, (Exec.iso i).symm ▸ he⟩

theorem while_skip (σ : BState Loc Val) (hf : σ.Finite) :
    ∃ E ∈ chainsFrom (Cmd.whileDo (.lit true) .skip).ptso σ, Infinite E.E := by
  obtain ⟨B, hB, heB⟩ := guard_exec true σ hf
  obtain ⟨K, hK, ⟨i⟩⟩ := exists_flushAroundCmd_of_pb (Cmd.skip : Cmd Loc Val).pb
    (L := []) (P := single .skip) (L' := []) rfl
  have heK : (σ, σ) ∈ Exec K := (Exec.iso i).symm ▸ skip_exec σ hf
  refine ⟨ofStream (fun _ => (σ, seq B K, σ)), ?_, inferInstanceAs (Infinite (ULift ℕ))⟩
  exact while_stream (C := (Cmd.skip : Cmd Loc Val).pt) (b := .lit true)
    (B := fun _ => B) (K := fun _ => K) (Ls := fun _ => []) (Ms := fun _ => [])
    (s := fun _ => σ) rfl (fun _ => hB) (fun _ => hK) (fun _ => Exec.seq heB heK)

end Silmaril.Proofs.Semantics.SparcTso.Observation
