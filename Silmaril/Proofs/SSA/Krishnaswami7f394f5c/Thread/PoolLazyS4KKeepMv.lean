module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGivenR.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepMv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KKeepMv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V79f482db.SC.Pool (StepDark)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}

theorem proof_kmv_rtg_left {α : Type u} {r p : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen (fun x y => r x y ∧ p x y) a b) : Relation.ReflTransGen r a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail hxy.1

theorem proof_kmv_one_lk {acc : Bool} {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (hm : (sdSys M sem (Env.lazyOf M sem E G Rs F)).move v acc w)
    (hz : LzStepTo M sem E G Rs F T V sn v.1 w.1) (hin : m ∈ v.2.1)
    (he : v.1.2.1.lk.val m = T.lk.val m) : m ∈ w.2.1 ∧ w.1.2.1.lk.val m = T.lk.val m := by
  have hk : w.1.2.1.lk.val m = v.1.2.1.lk.val m := by
    by_contra hne
    exact hne ((hz.2.1 m hne).trans he.symm)
  exact ⟨(hm.2.1 m).2 ⟨hin, hk⟩, hk.trans he⟩

theorem proof_kmv_one_th {acc : Bool} {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (hm : (sdSys M sem (Env.lazyOf M sem E G Rs F)).move v acc w)
    (hz : LzStepTo M sem E G Rs F T V sn v.1 w.1) (hin : m ∈ v.2.2)
    (he : v.1.2.1.th.val m = T.th.val m) : m ∈ w.2.2 ∧ w.1.2.1.th.val m = T.th.val m := by
  have hk : w.1.2.1.th.val m = v.1.2.1.th.val m := by
    by_contra hne
    exact hne ((hz.2.2 m hne).trans he.symm)
  exact ⟨(hm.2.2 m).2 ⟨hin, hk⟩, hk.trans he⟩

theorem proof_kmv_chain_lk {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen
      (fun a b => (sdSys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
        LzStepTo M sem E G Rs F T V sn a.1 b.1) v w)
    (hin : m ∈ v.2.1) (he : v.1.2.1.lk.val m = T.lk.val m) :
    m ∈ w.2.1 ∧ w.1.2.1.lk.val m = T.lk.val m := by
  induction h with
  | refl => exact ⟨hin, he⟩
  | tail _ hab ih => exact proof_kmv_one_lk hab.1 hab.2 ih.1 ih.2

theorem proof_kmv_chain_th {m : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen
      (fun a b => (sdSys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
        LzStepTo M sem E G Rs F T V sn a.1 b.1) v w)
    (hin : m ∈ v.2.2) (he : v.1.2.1.th.val m = T.th.val m) :
    m ∈ w.2.2 ∧ w.1.2.1.th.val m = T.th.val m := by
  induction h with
  | refl => exact ⟨hin, he⟩
  | tail _ hab ih => exact proof_kmv_one_th hab.1 hab.2 ih.1 ih.2

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem proof_olKeepMvOk : OLKeepMvOk sem M E own G F Jr c τ := by
  intro K O O' h
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, -, hmv, hz, hch, -⟩ :=
    h.mv
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := (h.fwd : OLRd.Fwd own O).toFwdAtW.names
  have hag : ∀ a ∈ sN, O'.θ a = O.θ a := fun a ha => h.θ a (hsub ha) (himg a ha)
  have hσ : O'.θ • O.r.2.1 = O.θ • O.r.2.1 := Supports.smul_eq_of_eqOn hsupp hag
  have hσ' : O'.r.2.1 = σr' := by rw [hr']
  refine ⟨fun n e he he' hside => ?_, fun n e he he' hside => ?_⟩
  · obtain ⟨R, le⟩ := e
    have hn : n ∈ sN := (Tbl.supports_lk (Cfg.supports_tbl hsupp) he).1
    have hθn := hag n hn
    have h1 : (O'.θ • O.r.2.1).lk.val (O'.θ n) = some (O'.θ • (R, le)) :=
      FMap.smul_val_of_some _ he
    have h2 : (O.θ • O.r.2.1).lk.val (O.θ n) = some (O.θ • (R, le)) :=
      FMap.smul_val_of_some _ he
    have hθe : O'.θ • (R, le) = O.θ • (R, le) := by
      rw [hσ, hθn, h2] at h1
      exact (Option.some.inj h1).symm
    have hT : ((O'.θ • σr').toTbl).lk.val (O.θ n) = some (O.θ • (R, le)) := by
      have h3 : (O'.θ • O'.r.2.1).lk.val (O'.θ n) = some (O'.θ • (R, le)) :=
        FMap.smul_val_of_some _ he'
      rw [hσ', hθn, hθe] at h3
      exact h3
    have hl : O.l.2.1.lk.val (O.θ n) = ((O'.θ • σr').toTbl).lk.val (O.θ n) := by
      rw [hT, hside.2]
      exact h2
    obtain ⟨hs1, hs2⟩ := proof_kmv_one_lk (v := (O.l, O.PL, O.PT)) hmv hz hside.1 hl
    obtain ⟨hf1, hf2⟩ := proof_kmv_chain_lk hch hs1 hs2
    refine ⟨⟨?_, ?_⟩, hθn, hθe⟩
    · rw [hθn]
      exact hf1
    · rw [hθn, hσ']
      exact hf2
  · obtain ⟨Q, te⟩ := e
    have hn : n ∈ sN := (Tbl.supports_th (Cfg.supports_tbl hsupp) he).1
    have hθn := hag n hn
    have h1 : (O'.θ • O.r.2.1).th.val (O'.θ n) = some (O'.θ • (Q, te)) :=
      FMap.smul_val_of_some _ he
    have h2 : (O.θ • O.r.2.1).th.val (O.θ n) = some (O.θ • (Q, te)) :=
      FMap.smul_val_of_some _ he
    have hθe : O'.θ • (Q, te) = O.θ • (Q, te) := by
      rw [hσ, hθn, h2] at h1
      exact (Option.some.inj h1).symm
    have hT : ((O'.θ • σr').toTbl).th.val (O.θ n) = some (O.θ • (Q, te)) := by
      have h3 : (O'.θ • O'.r.2.1).th.val (O'.θ n) = some (O'.θ • (Q, te)) :=
        FMap.smul_val_of_some _ he'
      rw [hσ', hθn, hθe] at h3
      exact h3
    have hl : O.l.2.1.th.val (O.θ n) = ((O'.θ • σr').toTbl).th.val (O.θ n) := by
      rw [hT, hside.2]
      exact h2
    obtain ⟨hs1, hs2⟩ := proof_kmv_one_th (v := (O.l, O.PL, O.PT)) hmv hz hside.1 hl
    obtain ⟨hf1, hf2⟩ := proof_kmv_chain_th hch hs1 hs2
    refine ⟨⟨?_, ?_⟩, hθn, hθe⟩
    · rw [hθn]
      exact hf1
    · rw [hθn, hσ']
      exact hf2

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

variable {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}

theorem proof_olNotGivenMvOk : OLNotGivenMvOk sem M E own G F Jr c c' τ := by
  intro K t e e' O O' h he1 n hN
  obtain ⟨_D, _σr, _σr', _q, _q', _B, _N, _lb, _z, _acc, _s, -, -, -, -, -, -, -, -, hmv, -, hch,
    -⟩ :=
    h.mv
  obtain ⟨sp, h1, h2, h3, h4, h5, h6, hrun⟩ := hN
  refine ⟨sp, ?_, ?_, h3, ?_, h5, ?_, ?_⟩ <;> rw [he1]
  · exact h1
  · exact h2
  · exact h4
  · exact h6
  · rw [h.sn]
    exact hrun.trans (sdDark_reach_of_answer n hmv (proof_kmv_rtg_left hch))

theorem proof_stepDark_of_tbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {Q : Type u} {X : Type u} [Nominal 𝔸 X] (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸}
    (h : v'.1.2.1.toTbl = v.1.2.1.toTbl) : StepDark n v v' := by
  refine ⟨fun ℓ _ hne => absurd ?_ hne, fun a _ hne => absurd ?_ hne⟩
  · rw [h]
  · rw [h]

theorem proof_olNotGivenSt_of_dark {s t : 𝔸} {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLSt own s O O') (he1 : e'.1 = e.1) {n : 𝔸}
    (hd : StepDark n (O.l, O.PL, O.PT) (O'.l, O'.PL, O'.PT))
    (hN : NotGiven M sem G F c c' τ Jr t e O n) : NotGiven M sem G F c c' τ Jr t e' O' n := by
  obtain ⟨sp, h1, h2, h3, h4, h5, h6, hrun⟩ := hN
  refine ⟨sp, ?_, ?_, h3, ?_, h5, ?_, ?_⟩ <;> rw [he1]
  · exact h1
  · exact h2
  · exact h4
  · exact h6
  · rw [h.sn]
    exact hrun.trans (Sys.Reach.step (sdDark_step_of n h.lz hd))

end

end SSA.V7f394f5c.SC.Pool
