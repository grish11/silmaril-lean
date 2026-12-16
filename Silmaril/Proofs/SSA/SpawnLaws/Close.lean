module

public import Silmaril.SSA.SpawnLaws.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Fault

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched)

-- Use the scheduler's two intermediate states, as in Krishnaswami's race_bind.
omit [Nominal 𝔸 Y] in
theorem finish_race (c : Tree S.R X) (d : Tree S.R Y) (hc : Tree.FinSupp 𝔸 c) :
    (s.race c d).bind finish = s.inter c d := by
  refine Tree.eq_of_bisim (fun l r => ∃ (c : Tree S.R X) (d : Tree S.R Y),
    Tree.FinSupp 𝔸 c ∧ ((l = (s.race c d).bind finish ∧ r = s.inter c d) ∨
    ((∀ x, c ≠ Tree.ret x) ∧ (∀ y, d ≠ Tree.ret y) ∧
    ((l = (s.raceL c d).bind finish ∧ r = s.interL c d) ∨
     (l = (s.raceR c d).bind finish ∧ r = s.interR c d))))) ?_
    ⟨c, d, hc, Or.inl ⟨rfl, rfl⟩⟩
  rintro l r ⟨c, d, hc, ⟨rfl, rfl⟩ | ⟨hn, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · by_cases h : ∃ y, d = Tree.ret y
    · obtain ⟨y, rfl⟩ := h
      left
      simp only [s.race_ret, Tree.ret_bind, finish, hc.fs_val, s.inter_ret_right]
    by_cases g : ∃ x, c = Tree.ret x
    · obtain ⟨x, rfl⟩ := g
      left
      simp only [s.race_ret_left, Tree.bind_assoc, Tree.ret_bind, finish, hc.fs_val,
        s.inter_ret_left]
    push Not at g h
    right; right; right
    rw [s.race_eq g h, s.inter_eq g h, Tree.bind_node]
    refine ⟨_, _, _, rfl, rfl, fun b => ⟨c, d, hc, Or.inr ⟨g, h, ?_⟩⟩⟩
    by_cases e : b = s.l
    · rw [ite_eq_left e, ite_eq_left e]; exact Or.inl ⟨rfl, rfl⟩
    · rw [ite_eq_right e, ite_eq_right e]; exact Or.inr ⟨rfl, rfl⟩
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · left; rw [s.raceL_bot, s.interL_bot, Tree.bot_bind]
    · exact (hn x rfl).elim
    · right; right; right
      rw [s.raceL_node, s.interL_node, Tree.bind_node]
      exact ⟨_, _, _, rfl, rfl, fun b => ⟨κ b, d, hc.sub b, Or.inl ⟨rfl, rfl⟩⟩⟩
  · rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · left; rw [s.raceR_bot, s.interR_bot, Tree.bot_bind]
    · exact (hm y rfl).elim
    · right; right; right
      rw [s.raceR_node, s.interR_node, Tree.bind_node]
      exact ⟨_, _, _, rfl, rfl, fun b => ⟨c, κ b, hc, Or.inl ⟨rfl, rfl⟩⟩⟩

omit [Nominal 𝔸 Y] in
theorem close_spawn_inter (t : Tree S.R PUnit.{u+1}) (d : Tree S.R Y)
    (ht : Tree.FinSupp 𝔸 t) :
    Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => Sched.lift 𝔸 d) =
      (s.inter t d).bind (fun p => Tree.ret p.2) := by
  obtain ⟨D, hD⟩ := ht
  rw [s.close_spawn_eq hD, ← finish_race s t d ⟨D, hD⟩]
  unfold Sched.lift
  rw [s.race_bind ⟨D, hD⟩, Tree.bind_assoc, Tree.bind_assoc]
  congr 1
  funext p
  rw [s.race_ret, Tree.ret_bind]
  obtain ⟨D', hD'⟩ := p.2.2
  rw [s.rest_eq hD']
  simp only [finish, s.inter_ret_right, Tree.bind_assoc, Tree.ret_bind]

theorem faults_close_spawn_iff (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R PUnit.{u+1}} {d : Tree S.R Y} {w : W} (g : Known D t d w) :
    M.Faults (Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => Sched.lift 𝔸 d)) w ↔
      PoolFault M false D t d w := by
  constructor
  · intro h
    by_contra no
    apply s.not_faults_close_spawn hE hI g _ h
    intro e f v hr
    have safe : ¬ AtFault M e f v := fun hf => no ⟨_, _, _, hr, by simp, hf⟩
    exact ⟨fun a κ eq bad => safe (.inl ⟨a, κ, eq, bad⟩),
      fun a κ eq bad => safe (.inr ⟨a, κ, eq, bad⟩)⟩
  · intro h
    rw [close_spawn_inter s t d ⟨D, g.s₁⟩]
    exact Halts.bind_left hE hE.fault (sd := ∅) (fun π _ p => Tree.smul_ret π p.2)
      ((faults_inter_iff s hE hI g).mpr h)

theorem spawn_ro (t : Tree S.R PUnit.{u+1}) (P : Set W) : M.Ro (Sched.spawnR 𝔸 t) P := by
  intro h _ f w _
  unfold Sched.spawnR
  refine ⟨M.not_faults_ret, .inr ⟨_, ⟨_, _, _, .ret _ _, rfl⟩, M.not_diverges_ret, ?_⟩⟩
  rintro o ⟨B, x, w', h, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.mp h
  rfl

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem inter_not_monotone (x : X) (y : Y) :
    ¬ Monotone (fun t : Tree S.R X => s.inter t (⊥ : Tree S.R Y)) ∧
    ¬ Monotone (fun t : Tree S.R Y => s.inter (⊥ : Tree S.R X) t) := by
  have ne : s.inter (⊥ : Tree S.R X) (⊥ : Tree S.R Y) ≠ ⊥ := by
    rw [s.inter_eq Tree.bot_ne_ret Tree.bot_ne_ret]
    exact (Tree.bot_ne_node _ _).symm
  constructor
  · intro h
    have le := h (show ⊥ ≤ Tree.ret x from bot_le)
    simp only [s.inter_ret_left, Tree.bot_bind] at le
    exact ne (le_bot_iff.mp le)
  · intro h
    have le := h (show ⊥ ≤ Tree.ret y from bot_le)
    simp only [s.inter_ret_right, Tree.bot_bind] at le
    exact ne (le_bot_iff.mp le)

end Silmaril.SSA.SpawnLaws.Proofs
