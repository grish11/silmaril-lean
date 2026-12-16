module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# From moving frames to a sequential equation

New bridge for Neel Krishnaswami's *ssa-v2*, `Std.HeapAlong` and
`Ref.Sound`. See `NOTICES/KrishnaswamiSSA`. Agreement along frames does
not compare faults. Moreover, the thread machine rejects some ghost actions.
We discharge these two obligations on the prefix only.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Nom Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {c d : I.T X} {w : W} {n sd : Finset 𝔸}

private theorem actions_reached {w' : W} {A : I.sig.Act → Prop} (hr : I.Mt.Reaches c w d w')
    (h : Machine.Acts A c) : Machine.Acts A d := by
  induction hr with
  | refl => exact h
  | step hs _ ih =>
    obtain ⟨a, κ, _, x, rfl, _, _, _, _, _, rfl⟩ := hs
    exact ih ((Machine.Acts.node h).2 x)

private theorem exits_lift {B : Finset 𝔸} {x : X} {v : W} (h : I.Mt.Exits c w B x v) :
    I.M.Exits c w B x v := by
  induction h with
  | ret => exact .ret _ _
  | step hs _ ih => exact .step (I.mt_sub.step hs) ih

/-- On a fault-free tree of permitted actions the two machines have identical
fixed-frame observations, including possible divergence. -/
theorem base_out (ha : Machine.Acts (Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) c)
    (hn : ¬ I.M.Faults c w) : I.M.out c w = I.Mt.out c w := by
  have ht : ¬ I.Mt.Faults c w := by
    rintro ⟨_, v, a, κ, hr, rfl, hf⟩
    have hp := (Machine.Acts.node (actions_reached hr ha)).1
    exact hn ⟨_, v, a, κ, I.mt_sub.reaches hr, rfl,
      (Machine.only_step_of hp v).symm.trans hf⟩
  have hx : ∀ B x v, I.M.Exits c w B x v ↔ I.Mt.Exits c w B x v :=
    fun _ _ _ => ⟨fun h => I.mt_sub.exits_of h ht, exits_lift⟩
  have hd : I.M.Diverges c w ↔ I.Mt.Diverges c w := by
    refine ⟨fun h => I.mt_sub.diverges_of h ht, ?_⟩
    rintro ⟨D, h, step⟩
    refine ⟨D, h, fun u v h' => ?_⟩
    rcases step u v h' with he | ⟨B, u', v', hs, hu⟩
    · exact .inl he
    · exact .inr ⟨B, u', v', I.mt_sub.step hs, hu⟩
  simp only [Machine.out, hn, ht, hx, hd]

/-- A common supported continuation may use any base actions. The two
nonfaulting premises are supplied by the endpoint typings of an equation. -/
theorem bind_agreeNom (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {κ : X → I.T Y}
    (ha : Machine.Acts (Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) c)
    (hb : Machine.Acts (Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) d)
    (hc : Supports (↑n : Set 𝔸) c) (hd : Supports (↑n : Set 𝔸) d)
    (hk : FunSupports (↑sd : Set 𝔸) κ)
    (hl : ¬ I.M.Faults (Tree.bind c κ) w) (hr : ¬ I.M.Faults (Tree.bind d κ) w)
    (he : I.Mt.AgreeNom n c d w) :
    I.M.out (Tree.bind c κ) w = I.M.out (Tree.bind d κ) w := by
  have h0 := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hn := Machine.not_faults_of_bind h0 hk hl
  have hm := Machine.not_faults_of_bind h0 hk hr
  have ec := base_out ha hn
  have ed := base_out hb hm
  have get : ∀ t : I.T X, ¬ I.M.Faults t w → I.M.out t w = I.Mt.out t w → ¬ I.Mt.Faults t w := by
    intro t h eq hf
    simp [Machine.out, h, hf] at eq
  apply Machine.out_bind_congr h0 (Machine.withGhost_noInvent hI hW) hc hd hk
  rw [ec, ed, Machine.out_eq_iff]
  have e := Model.mt_equivariant hE
  have i := Model.mt_noInvent hI hW
  exact ⟨iff_of_false (get _ hn ec) (get _ hm ed), fun _ =>
    ⟨fun _ => ⟨he.exitsTo e, he.symm.exitsTo e⟩,
      ⟨he.diverges e i hc, he.symm.diverges e i hd⟩⟩⟩

end SSA.RuleCorrespondence.Proofs
