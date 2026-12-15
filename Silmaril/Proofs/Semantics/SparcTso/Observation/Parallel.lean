module

public import Silmaril.Semantics.SparcTso.Observation.Defs
import Silmaril.Semantics.Pomset.Core.Thms
import Silmaril.Semantics.SparcTso.Unbuffer.Thms
import Silmaril.Semantics.SparcTso.Laws.Thms
import Silmaril.Semantics.SparcTso.PhasedTso.Thms

public section

namespace Silmaril.Proofs.Semantics.SparcTso.Observation

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset Phased
universe v w
variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]
variable {σ : BState Loc Val} {E : EPomset Loc Val (BState Loc Val)}

/-- Cross-thread pairs are unordered. In a chain, events from distinct
phases are ordered, so every cross-thread pair occupies the same phase. -/
private theorem par_one_phase (h : TsoPhasedSeq σ E) {P Q : TPomset Loc Val}
    (hp : Nonempty P.E) (hq : Nonempty Q.E) (i : Iso (par P Q) (proj E)) :
    Subsingleton E.E := by
  let phase (a : (par P Q).E) : E.E := (i.toEquiv a).1
  have same (a : P.E) (b : Q.E) : phase (.inl a) = phase (.inr b) := by
    rcases PhasedSeq.isLinear Exec BState.upd h (phase (.inl a)) (phase (.inr b)) with
      (he | hab) | hba
    · exact he
    · exact False.elim ((i.lt_iff (.inl a) (.inr b)).mp (Or.inl hab))
    · exact False.elim ((i.lt_iff (.inr b) (.inl a)).mp (Or.inl hba))
  obtain ⟨a⟩ := hp
  obtain ⟨b⟩ := hq
  have allEvents (x : (par P Q).E) : phase x = phase (.inl a) := by
    cases x with
    | inl a' => exact (same a' b).trans (same a b).symm
    | inr b' => exact (same a b').symm
  have allPhases (k : E.E) : k = phase (.inl a) := by
    obtain ⟨e⟩ := Exec.nonempty (PhasedSeq.validPhase Exec BState.upd h k).2
    obtain ⟨x, hx⟩ := i.toEquiv.surjective ⟨k, e⟩
    exact (congrArg Sigma.fst hx).symm.trans (allEvents x)
  exact ⟨fun j k => (allPhases j).trans (allPhases k).symm⟩

theorem par_subsingleton (c d : Cmd Loc Val) (h : E ∈ chainsFrom (Cmd.par c d).ptso σ) :
    Subsingleton E.E := by
  obtain ⟨hs, P, hP, ⟨i⟩⟩ := h
  obtain ⟨A, B, R, M, N, hL, hR, hM, rfl⟩ := mem_flushAroundCmd.mp hP
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hL.symm
  obtain ⟨P, Q, hp, hq, hR⟩ := hR
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hR
  obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hM.symm
  let j := (seqCongr Buf.pomsetNil (Iso.refl (par P Q))).trans (emptySeq (par P Q))
  exact par_one_phase hs (c.pt_nonempty hp) (d.pt_nonempty hq)
    ((i.trans (flushNothing _)).trans j).symm

theorem par_while_infinite (c : Cmd Loc Val) (b : BExp Loc Val) (d : Cmd Loc Val)
    (hc : c.ppo.Nonempty) (hb : (b.ppoAt true).Nonempty) (hd : d.ppo.Nonempty) :
    ∃ P ∈ (Cmd.par c (.whileDo b d)).ptso, ¬ Finite P.E := by
  obtain ⟨_, hc⟩ := hc
  obtain ⟨_, hb⟩ := hb
  obtain ⟨_, hd⟩ := hd
  obtain ⟨C, hC, _⟩ := Cmd.exists_ptso_unbuffer hc
  obtain ⟨B, hB, _⟩ := b.exists_pt_unbuffer hb
  obtain ⟨K, hK, _⟩ := Cmd.exists_ptso_unbuffer hd
  let Ω := omegaSeq fun _ => seq B K
  have hω : (Ω, []) ∈ unrollOmegaTso b d.pt [] :=
    ⟨fun _ => [], fun _ => [], fun _ => B, fun _ => K, rfl, fun _ => hB, fun _ => hK, rfl⟩
  obtain ⟨W, hW, ⟨i⟩⟩ := exists_flushAroundCmd_of_pb (Cmd.whileDo b d).pb
    (show (Ω, []) ∈ (Cmd.whileDo b d).pb [] from Or.inr hω)
  have hp : (seq (Buf.pomset []) (par C W), []) ∈ (Cmd.par c (.whileDo b d)).pb [] :=
    ⟨C, W, hC, hW, rfl⟩
  obtain ⟨P, hP, ⟨j⟩⟩ := exists_flushAroundCmd_of_pb _ hp
  refine ⟨P, hP, fun hf => ?_⟩
  have hpar := ((finite_seq_iff _ _).mp ((finite_iff_of_iso j).mp hf)).2
  have hw := ((finite_par_iff _ _).mp hpar).2
  exact not_finite_unrollOmegaTso b hω ((finite_iff_of_iso i).mp hw)

end Silmaril.Proofs.Semantics.SparcTso.Observation
