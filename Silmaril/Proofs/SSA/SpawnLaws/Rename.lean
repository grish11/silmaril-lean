module

public import Silmaril.Proofs.SSA.SpawnLaws.Fault

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched) {D B : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {w w' : W}

private theorem exits {x : X} {y : Y} (run : JointExit M c d w B x y w') :
    M.Exits (s.inter c d) w B (x, y) w' := by
  induction run with
  | ret => rw [s.inter_ret_left, Tree.ret_bind]; exact .ret ..
  | step hs _ ih =>
    obtain ⟨hs, _, known, apart⟩ := hs
    rcases inter_step s known hs apart with act | ⟨_, ch, act⟩
    · exact .step act ih
    · simpa using Exits.step ch (Exits.step act ih)

include s in
theorem rename_exit (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w)
    {x : X} {y : Y} (run : JointExit M c d w B x y w') :
    M.PExitsTo D c d w (Res.mk B ((x, y), w')) :=
  (s.exitsTo_inter_iff hE hI g _).mp ⟨_, _, _, exits s run, rfl⟩

theorem joint_of_apart (hI : M.NoInvent) (g : Known D c d w)
    {x : X} {y : Y} (run : M.PExits D c d w B x y w') : JointExit M c d w B x y w' := by
  induction run with
  | ret => exact .ret ..
  | step hs hd _ ih =>
    refine .step ⟨hs, _, g, hd⟩ (ih ?_)
    cases hs with
    | left h => exact g.left hI h
    | right h => exact g.right hI h

private theorem diverges (hI : M.NoInvent) (g : Known D c d w) (run : JointDiv M c d w) :
    M.Diverges (s.inter c d) w := by
  obtain ⟨I, start, unfoldI⟩ := run
  let J := fun t v => ∃ D : Finset 𝔸, ∃ a b, Known D a b v ∧ I a b v ∧ t = s.inter a b
  refine ⟨fun t v => J t v ∨ M.Diverges t v ∨ ∃ B t' v', M.Step t v B t' v' ∧ J t' v',
    .inl ⟨D, c, d, g, start, rfl⟩, ?_⟩
  intro t v h
  have expand (ht : M.Diverges t v) : t = ⊥ ∨ ∃ B t' v', M.Step t v B t' v' ∧
      (J t' v' ∨ M.Diverges t' v' ∨ ∃ B e u, M.Step t' v' B e u ∧ J e u) := by
    rcases ht.unfold with bot | ⟨B, e, u, hs, tail⟩
    · exact .inl bot
    · exact .inr ⟨B, e, u, hs, .inr (.inl tail)⟩
  rcases h with ⟨D, a, b, g, hi, rfl⟩ | hd | ⟨B, e, u, hs, tail⟩
  · rcases unfoldI _ _ _ hi with bot | bot | ⟨B, a', b', v', ⟨hs, F, gf, apart⟩, hi'⟩
    · exact expand (s.divD_of_pDiv hI
        ⟨fun _ a _ _ => a = ⊥, bot, fun _ _ _ _ h => Or.inl h⟩ g).diverges
    · exact expand (s.divD_of_pDiv hI
        ⟨fun _ _ b _ => b = ⊥, bot, fun _ _ _ _ h => Or.inr (Or.inl h)⟩ g).diverges
    · have next : J (s.inter a' b') v' := by
        refine ⟨F ∪ B, a', b', ?_, hi', rfl⟩
        cases hs with
        | left h => exact gf.left hI h
        | right h => exact gf.right hI h
      rcases inter_step s gf hs apart with act | ⟨_, ch, act⟩
      · exact .inr ⟨_, _, _, act, .inl next⟩
      · exact .inr ⟨_, _, _, ch, .inr (.inr ⟨_, _, _, act, next⟩)⟩
  · exact expand hd
  · exact .inr ⟨B, e, u, hs, .inl tail⟩

include s in
theorem rename_div_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w) :
    JointDiv M c d w ↔ M.PDiv D c d w := by
  constructor
  · intro h
    exact s.pDiv_of_divD hI ((diverges s hI g h).divD hE hI (g.inter s) D) g
  · rintro ⟨I, start, unfoldI⟩
    refine ⟨fun a b v => ∃ F, Known F a b v ∧ I F a b v, ⟨D, g, start⟩, ?_⟩
    rintro a b v ⟨F, gf, hi⟩
    rcases unfoldI _ _ _ _ hi with bot | bot | ⟨B, a', b', v', hs, apart, next⟩
    · exact .inl bot
    · exact .inr (.inl bot)
    · refine .inr (.inr ⟨B, a', b', v', ⟨hs, F, gf, apart⟩, F ∪ B, ?_, next⟩)
      cases hs with
      | left h => exact gf.left hI h
      | right h => exact gf.right hI h

theorem exitsTo_race_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w)
    (o : Res 𝔸 ((Y × FsTree 𝔸 S X) × W)) :
    M.ExitsTo (s.race c d) w o ↔ ∃ B t y v,
      M.PUntil D c d w B t y v ∧ Res.mk B ((y, Tree.fs 𝔸 t), v) = o := by
  constructor
  · rintro ⟨B, z, v, run, rfl⟩
    obtain ⟨B', ⟨y, r⟩, v', run', eq⟩ := run.exitsD hE D
    obtain ⟨t, rfl, ht⟩ := (s.exitsD_race_iff hI g).mp run'
    exact ⟨B', t, y, v', ht, eq.symm⟩
  · rintro ⟨B, t, y, v, ht, rfl⟩
    exact ⟨B, _, v, ((s.exitsD_race_iff hI g).mpr ⟨t, rfl, ht⟩).exits, rfl⟩

theorem exitsTo_close_spawn_iff (hE : M.Equivariant) (hI : M.NoInvent)
    {t : Tree S.R PUnit.{u+1}} (g : Known D t d w) (o : Res 𝔸 (Y × W)) :
    M.ExitsTo (Sched.close (s.seqS (Sched.spawnR 𝔸 t) fun _ => Sched.lift 𝔸 d)) w o ↔
      ∃ B y v, M.PExits D t d w B PUnit.unit y v ∧ Res.mk B (y, v) = o := by
  constructor
  · rintro ⟨B, y, v, run, rfl⟩
    obtain ⟨B', y', v', run', eq⟩ := run.exitsD hE D
    exact ⟨B', y', v', (s.exitsD_close_spawn hI g).mp run', eq.symm⟩
  · rintro ⟨B, y, v, run, rfl⟩
    exact ⟨B, y, v, ((s.exitsD_close_spawn hI g).mpr run).exits, rfl⟩

end Silmaril.SSA.SpawnLaws.Proofs
