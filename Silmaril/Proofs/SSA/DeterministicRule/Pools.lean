module

public import Silmaril.SSA.DeterministicRule.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.PoolBisim.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms

/-!
Use P7 in the forward direction for all typed trees. Use Neel Krishnaswami's P9b
in the reverse direction only on embedded trees, at parts with empty tokens.
-/

public section

namespace SSA.DeterministicRule.Proofs

open Nom SepAlg Ref
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ l .reg} {P : CAssn T Γ}

theorem sequentialChoice (hr : Sequential r) (hr' : Sequential r') :
    Sequential (CTm.choice r r') := by
  intro γ
  obtain ⟨a, ha, ea⟩ := hr γ
  obtain ⟨b, hb, eb⟩ := hr' γ
  refine ⟨Tree.bind (I.inhale (.sum .unit .unit) (choiceFam I γ)) (pick a b), ?_, ?_⟩
  · have hk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (pick (I := I) a b) := by
      rintro π hπ (u | u)
      · exact ha π hπ
      · exact hb π hπ
    have hs := Tree.supports_bind (supports_inhale
      (Assn.emp : Assn I (.sum .unit .unit :: Γ)) γ) hk
    rwa [Set.union_self] at hs
  · rw [CTm.den_choice, ea, eb, Tree.thrF_bind]
    congr 1
    funext x
    cases x <;> rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem ofTyped (hL : ∀ a, I.mach.LocalAct a) (h : TEqAt L r r' P) : PoolEqAt r r' P := by
  intro γ q hq D hD hqD
  have he := (h γ q hq D hD hqD).equivS hW1 (Model.mt_persAct hL hW1)
    (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
  exact ⟨he.1.shows, he.2.shows⟩

/-- Transport the interpretation of *both* equation forms. The two typing
forms are independent of the choice of equality. -/
theorem semPool (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    {𝓔 : CEffAlg T} {j : CJudg T 𝓔} {Es : EffSem I}
    (h : j.Sem (fun _ => EqSem.ofTEq T hE hI hW1 hLP) Es) :
    j.Sem (fun _ => EqSem.pool T hE hI hW1 hL) Es := by
  have lift : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
      {a b : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml},
      RelAt (EqSem.ofTEq T hE hI hW1 hLP) L γ D a b q →
      RelAt (EqSem.pool T hE hI hW1 hL) L γ D a b q := by
    intro Γ l L γ D a b q he
    have ht := he.2.2
    exact ⟨ht.unfold.safe, ht.symm.unfold.safe, ht.equivS hW1 (Model.mt_persAct hL hW1)
      (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul⟩
  cases j with
  | reg | lab => exact h
  | eqReg => exact fun γ q hq D hD hqD => lift (h γ q hq D hD hqD)
  | eqLab => exact fun γ e q hq D hD hqD => lift (h γ e q hq D hD hqD)

/-- P9b recovers agreement of the underlying model trees. Inject their exits as
left summands to get agreement of the cuts, then select the first choice branch. -/
theorem ofPoolChoice (hr : Sequential r) (hr' : Sequential r')
    (hp : ∀ γ q, q ∈ P.sat γ → q.1.2 = emp)
    (hle : PoolEqAt (CTm.choice r r') r' P) : CRefReg r r' P := by
  intro γ q hq D hD hqD
  have hE' := Model.mt_equivariant (I := I) hE
  have hI' := Model.mt_noInvent (I := I) hI hW1
  have hh := Machine.supp_fst_sub hqD
  obtain ⟨a, ha, ea⟩ := sequentialChoice hr hr' γ
  obtain ⟨b, hb, eb⟩ := hr' γ
  have haD := ha.mono (Finset.coe_subset.2 hD)
  have hbD := hb.mono (Finset.coe_subset.2 hD)
  have hab := hle γ q hq D hD hqD
  have hpart : q.1 = (q.1.1, emp) := Prod.ext rfl (hp γ q hq)
  rw [ea, eb, hpart] at hab
  have hag : I.Mt.AgreeNom D a b q.1.1 := Machine.agreeNom_iff.2
    ⟨Pool.ShowsLeS.refNom hW1 hE' hI' T.sem_smul none (Pool.stopOk_empty none)
      (fun _ e => nomatch e) haD hbD hh hab.1,
     Pool.ShowsLeS.refNom hW1 hE' hI' T.sem_smul none (Pool.stopOk_empty none)
      (fun _ e => nomatch e) hbD haD hh hab.2⟩
  have he : I.Mt.AgreeNom D (Tree.cut ((CTm.choice r r').den γ))
      (Tree.cut (r'.den γ)) q.1.1 := by
    rw [ea, eb, Tree.cut_thrF, Tree.cut_thrF]
    exact Machine.AgreeNom.bind hE' hI' hW1 haD hbD hh
      (Tree.funSupports_ret_inl _) (Tree.funSupports_ret_inl _) hag
      (fun _ _ _ => Machine.AgreeNom.refl _ _ _)
  exact (refNom_cut_choice r r' γ D q.1.1 (.inl PUnit.unit)).trans (Machine.agreeNom_iff.1 he).1

end SSA.DeterministicRule.Proofs
