module

public import Silmaril.SSA.FixedFrame.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms
import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-!
# Divergence with or without releasing the token

Silmaril proof of §7.4(d) in Neel Krishnaswami's *ssa-v2*, using his
`DetCounter` machine, `oneOut_freeBot` and `not_agreeNom_bot_freeBot`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.FixedFrame.Token.Proofs
open Nom SepAlg Machine DetCounter

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The token is needed only while the release is pending. -/
private def pending (c : Tree sig.{u}.R PUnit.{u + 1}) (h : DetCounter.Tok.{u}) : Prop :=
  c = ⊥ ∨ (c = freeBot ∧ h = Tok.held)

private theorem local_pending : (mach 𝔸).LocalInv pending where
  frame := by
    intro c h g w B c' w' hp hj hs
    rcases hp with rfl | ⟨rfl, rfl⟩
    · exact ((mach 𝔸).not_step_bot hs).elim
    · obtain ⟨rfl, rfl⟩ := join_held hj
      obtain ⟨_, rfl, rfl⟩ := step_freeBot hs
      exact ⟨Tok.absent, join_emp _, .inl rfl⟩
  move := by
    intro c h g w B c' w' h' g₂ w₂ hp hj hs hj' hj₂ _
    rcases hp with rfl | ⟨rfl, rfl⟩
    · exact ((mach 𝔸).not_step_bot hs).elim
    · obtain ⟨rfl, rfl⟩ := join_held hj
      obtain ⟨rfl, rfl⟩ := join_held hj₂
      exact ⟨w', hj', hs⟩
  safe := by
    intro c h g w a κ hp hj he hf
    rcases hp with rfl | ⟨rfl, rfl⟩
    · exact Tree.bot_ne_node a κ he
    · obtain ⟨_, rfl⟩ := join_held hj
      exact oneOut_freeBot.1 ⟨_, _, a, κ, .refl _ _, he, hf⟩

private theorem unblocked_pending : (mach 𝔸).Unblocked pending := by
  intro c h g w a κ O hp hj he hs
  rcases hp with rfl | ⟨rfl, rfl⟩
  · exact (Tree.bot_ne_node a κ he).elim
  · obtain ⟨_, rfl⟩ := join_held hj
    obtain rfl := Tree.node_act_inj he
    cases hs
    exact Set.singleton_nonempty _

theorem local_unblocked :
    ∃ L : Tree sig.{u}.R PUnit.{u + 1} → DetCounter.Tok.{u} → Prop,
      (mach 𝔸).LocalInv L ∧ (mach 𝔸).Unblocked L ∧ L ⊥ Tok.held ∧ L freeBot Tok.held := by
  exact ⟨pending, local_pending, unblocked_pending, .inl rfl, .inr ⟨rfl, rfl⟩⟩

private theorem freeBot_div : (mach 𝔸).Diverges freeBot Tok.held :=
  Diverges.step freeBot_step (mach 𝔸).diverges_bot

private theorem no_exit_freeBot (o : Res 𝔸 (PUnit.{u + 1} × DetCounter.Tok.{u})) :
    ¬ (mach 𝔸).ExitsTo freeBot Tok.held o := by
  rcases (oneOut_freeBot (𝔸 := 𝔸)).2 with ⟨_, hn⟩ | ⟨_, _, hd, _⟩
  · exact hn o
  · exact (hd freeBot_div).elim

theorem agree_bot_freeBot : (mach 𝔸).Agree ⊥ freeBot {Tok.held} := by
  rintro _ rfl g w hj
  obtain ⟨_, rfl⟩ := join_held hj
  refine out_eq_iff.mpr ⟨iff_of_false (mach 𝔸).not_faults_bot oneOut_freeBot.1,
    fun _ => ⟨?_, iff_of_true (mach 𝔸).diverges_bot freeBot_div⟩⟩
  intro o
  refine iff_of_false ?_ (no_exit_freeBot o)
  rintro ⟨_, _, _, he, _⟩
  exact (mach 𝔸).not_exits_bot he

theorem strict (s : Finset 𝔸) :
    Beside (mach 𝔸) s ⊥ freeBot Tok.held ∧ ¬ (mach 𝔸).AgreeNom s ⊥ freeBot Tok.held := by
  obtain ⟨L, hL, hn, hb, hr⟩ := local_unblocked (𝔸 := 𝔸)
  refine ⟨par_congr mach_equivariant mach_noInvent tok_w1 hL hL hn hn hb hr
    (fun π _ => Tree.smul_bot π) (fun π _ => smul_freeBot π) agree_bot_freeBot, ?_⟩
  exact not_agreeNom_bot_freeBot s

/-- In this machine we can drop the name bound on the peer entirely: the explicit
release uses no names, and projecting an exit needs no support hypothesis. -/
theorem pools {Y : Type u} [Nominal 𝔸 Y] (D : Finset 𝔸) (t : Tree sig.{u}.R Y)
    (hf : ¬ (mach 𝔸).Faults t Tok.absent) :
    PoolAgree (mach 𝔸) D ⊥ t freeBot t Tok.held ∧
      (mach 𝔸).PDiv D freeBot t Tok.held ∧ ∀ o, ¬ (mach 𝔸).PExitsTo D freeBot t Tok.held o := by
  obtain ⟨L, hL, _, hb, hr⟩ := local_unblocked (𝔸 := 𝔸)
  have hJ := persInv_acts (X := Y) (𝒜 := fun _ => True) (tok_w1 (𝔸 := 𝔸))
    (fun a _ => mach_persAct a)
  have ht := And.intro (acts_true t) hf
  have no_exit : ∀ (c : Tree sig.{u}.R PUnit.{u + 1}), L c Tok.held →
      (∀ o, ¬ (mach 𝔸).ExitsTo c Tok.held o) → ∀ o, ¬ (mach 𝔸).PExitsTo D c t Tok.held o := by
    rintro c hc hn o ⟨_, _, _, _, he, _⟩
    obtain ⟨_, _, _, _, _, ec, _⟩ := he.proj hL.persInv hJ hc ht (join_emp _) (join_emp _)
    exact hn _ ⟨_, _, _, ec, rfl⟩
  have nb := no_exit ⊥ hb (by rintro _ ⟨_, _, _, he, _⟩; exact (mach 𝔸).not_exits_bot he)
  have nr := no_exit freeBot hr no_exit_freeBot
  have db : ∀ d v, (mach 𝔸).PDiv d (⊥ : Tree sig.{u}.R PUnit.{u + 1}) t v :=
    fun _ _ => ⟨fun _ c _ _ => c = ⊥, rfl, fun _ _ _ _ he => .inl he⟩
  have dr : (mach 𝔸).PDiv D freeBot t Tok.held :=
    PDiv.step (.left freeBot_step) (Finset.disjoint_empty_left _) (db _ _)
  exact ⟨⟨fun _ _ _ h => h.safe hL.persInv hJ hb ht (join_emp _) (join_emp _),
    fun _ _ _ h => h.safe hL.persInv hJ hr ht (join_emp _) (join_emp _),
    fun o => iff_of_false (nb o) (nr o), iff_of_true (db _ _) dr⟩, dr, nr⟩

theorem take_progress (D : Finset 𝔸) :
    ¬ (mach 𝔸).Faults takeT Tok.absent ∧ PoolAgree (mach 𝔸) D ⊥ takeT freeBot takeT Tok.held ∧
      (mach 𝔸).PReaches D freeBot takeT Tok.held ⊥ (Tree.ret PUnit.unit) Tok.held ∧
      ∀ c w, ¬ (mach 𝔸).PReaches D (⊥ : Tree sig.{u}.R PUnit.{u + 1}) takeT Tok.held
        c (Tree.ret PUnit.unit) w := by
  have hf : ¬ (mach 𝔸).Faults takeT Tok.absent := by
    intro hf
    cases faults_node_ret.mp hf
  refine ⟨hf, (pools D takeT hf).1, ?_, ?_⟩
  · exact .step (.left freeBot_step) (Finset.disjoint_empty_left _) <|
      .step (.right takeT_step) (Finset.disjoint_empty_left _) (.refl _ _ _ _)
  · intro c w
    generalize he : (Tree.ret PUnit.unit : Tree sig.{u}.R PUnit.{u + 1}) = e
    intro hr
    cases hr with
    | refl => exact Tree.ret_ne_node _ _ _ he
    | step hs _ _ =>
      cases hs with
      | left hb => exact (mach 𝔸).not_step_bot hb
      | right ht => cases (step_takeT ht).1

end SSA.FixedFrame.Token.Proofs
