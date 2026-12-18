module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdLoose.Defs
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdLoose

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdLoose
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve4af7af9.SC.Pool (TokRel)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem loose_empty (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) : Loose sem σ g ∅ :=
  proof_loose_empty σ g

theorem Loose.mono {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {A A' : Finset 𝔸}
    (h : Loose sem σ g A) (hA : A' ⊆ A) : Loose sem σ g A' :=
  Loose.proof_mono h hA

theorem Loose.congr_set {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {A A' : Finset 𝔸}
    (h : Loose sem σ g A) (e : A' = A) : Loose sem σ g A' :=
  Loose.proof_congr_set h e

theorem Loose.env_snd {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : Loose sem σ g A) (e : g'.2 = g.2) : Loose sem σ g' A :=
  Loose.proof_env_snd h e

theorem loose_runs_sub {a c : Part 𝔸 W Fml} (h : Sub a c) {n : 𝔸} {v : Excl Fml}
    (hn : a.2.2.2.val n = some v) : c.2.2.2.val n = some v :=
  proof_loose_runs_sub h hn

theorem loose_runs_bigJoin {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {z : Part 𝔸 W Fml} (h : BigJoin f s z) {n : 𝔸} {v : Excl Fml}
    (hn : z.2.2.2.val n = some v) : ∃ i ∈ s, (f i).2.2.2.val n = some v :=
  proof_loose_runs_bigJoin h hn

theorem Loose.whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : Loose sem σ g A) (hz : BigJoin (σ.part g) σ.slots z) : LooseW sem σ.toTbl z A :=
  Loose.proof_whole h hz

theorem Loose.of_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : LooseW sem σ.toTbl z A) (hz : BigJoin (σ.part g) σ.slots z) : Loose sem σ g A :=
  Loose.proof_of_whole h hz

theorem LooseW.of_tokRel {σ σ' : Cfg 𝔸 S W Fml X} {z z' : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : LooseW sem σ.toTbl z A) (hr : TokRel sem σ σ' z z') : LooseW sem σ'.toTbl z' A :=
  LooseW.proof_of_tokRel h hr

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem Move.tokRel {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g') σ'.slots z') : TokRel sem σ σ' z z' :=
  Move.proof_tokRel hm hF hz'

theorem Loose.move {σ σ' : Cfg 𝔸 S W Fml X} {g g' z : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    {A : Finset 𝔸} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z) (hF' : Fits sem σ' g')
    (h : Loose sem σ g A) : Loose sem σ' g' A :=
  Loose.proof_move hm hF hF' h

theorem Loose.step {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N A : Finset 𝔸}
    (hs : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (h : Loose sem σ g A) :
    Loose sem σ' g A :=
  Loose.proof_step hs hF h

theorem Loose.grow (hN : TokNamed sem) {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    {A B D : Finset 𝔸} (h : Loose sem σ g A)
    (hD : ∀ i ∈ σ.slots, supp (𝔸 := 𝔸) (σ.part g i) ⊆ D) (hB : Disjoint B D) :
    Loose sem σ g (A ∪ B) :=
  Loose.proof_grow hN h hD hB

theorem Loose.grow_known (hN : TokNamed sem) {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {A B : Finset 𝔸} (hK : Known E D σ q)
    (h : Loose sem σ (E.part q) A) (hB : Disjoint B D) : Loose sem σ (E.part q) (A ∪ B) :=
  Loose.proof_grow_known hN hK h hB

end

end SSA.V76b54c82.SC.Pool
