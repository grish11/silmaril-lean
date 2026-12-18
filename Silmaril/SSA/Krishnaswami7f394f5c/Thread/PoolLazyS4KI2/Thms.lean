module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (PreKn PreLink RdL S4I2 S4I2k S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem i2_inv_eq {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {Dr Dl : Finset 𝔸}
    (h : PreKn θ pre Dr Dl) (hag : ∀ a ∈ Dr, θ a ∈ Dl → θ' a = θ a) :
    ∀ b ∈ pre, θ'⁻¹ b.2 = θ⁻¹ b.2 :=
  proof_i2_inv_eq h hag

theorem i2_start_nil {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hp : r.2.2.1.pool = FMap.empty) :
    ∀ b ∈ pre, False :=
  proof_i2_start_nil h hp

theorem i2b_pre_notG {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) : ∀ b ∈ pre, b.2 ∉ G :=
  proof_i2b_pre_notG h

theorem i2b_pre_notSd {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {sd : Finset 𝔸} (hsd : sd ⊆ G) :
    ∀ b ∈ pre, θ⁻¹ b.2 ∉ sd :=
  proof_i2b_pre_notSd h hsd

theorem i2_bsEnv_pool {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × L.Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml X} {acc : Bool} (h : BsEnv sem L a B N lb acc b) :
    b.1.pool = a.1.pool :=
  proof_i2_bsEnv_pool h

theorem i2_bsThr_pool {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × L.Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml X} (h : BsThr M sem L a B N lb b) :
    a.1.pool ≠ FMap.empty :=
  proof_i2_bsThr_pool h

theorem i2_link_pre {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸} {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    {q q' : (Env.goOn M sem E F d).Q} {D Dl : Finset 𝔸}
    (hl : PreLink θ pre pre' (q.1.pool = FMap.empty) D Dl)
    (hf : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l') (hr : r'.2.2 = q')
    (hq : q.1.pool = FMap.empty → q'.1.pool = FMap.empty) : ∀ b ∈ pre', b ∈ pre :=
  proof_i2_link_pre hl hf hr hq

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem i2_mv_pre
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O')
    (hK : ∀ σr σr' q B N lb acc q', K σr σr' q B N lb acc q' →
      q.1.pool = FMap.empty → q'.1.pool = FMap.empty)
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 :=
  proof_i2_mv_pre h hK hk

theorem i2_mvR_pre {O O' : OLRd M sem E G F c τ Jr} (h : OLMvR own O O')
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 :=
  proof_i2_mvR_pre h hk

theorem i2_mvE_pre {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O')
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 :=
  proof_i2_mvE_pre h hk

theorem i2_st_pre {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLSt own s O O')
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 :=
  proof_i2_st_pre h hk

theorem i2_stage_pre {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') (hkd : kd ≠ .cont) :
    ∀ b ∈ pre', b ∈ pre ∧ θ'⁻¹ b.2 = θ⁻¹ b.2 :=
  proof_i2_stage_pre ctx hkd

theorem i2_ct {t : 𝔸} {p p' : RdL M sem E G F c τ Jr} (h : OLCt own t p.2 p'.2)
    (he : p'.1.1 = p.1.1) {n : 𝔸} (hN : NotGiven M sem G F c c' τ Jr t p.1 p.2 n) :
    NotGiven M sem G F c c' τ Jr t p'.1 p'.2 n :=
  proof_i2_ct h he hN

theorem i2_same {t : 𝔸} {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)}
    (hI2 : S4I2 M sem E G F Jr c c' τ t Ls) (hI2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail)
    (hst : ∀ b ∈ pre', b ∈ pre ∧ θ'⁻¹ b.2 = θ⁻¹ b.2) (hlen : Ls'.length = Ls.length)
    (hpre : ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ls'.length), ∀ b ∈ Ls'[i].2.pre,
      b ∈ Ls[i].2.pre ∧ Ls'[i].2.θ⁻¹ b.2 = Ls[i].2.θ⁻¹ b.2)
    (hkeep : ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ls'.length) (n : 𝔸),
      ((∃ (j : ℕ) (hj : j < i), ∃ b ∈ (Ls'[j]'(by omega)).2.pre,
          n = (Ls[j]'(by omega)).2.θ⁻¹ b.2) ∨ (0 < i ∧ ∃ b ∈ pre', n = θ⁻¹ b.2)) →
      NotGiven M sem G F c c' τ Jr t Ls[i].1 Ls[i].2 n →
      NotGiven M sem G F c c' τ Jr t Ls'[i].1 Ls'[i].2 n) :
    S4I2 M sem E G F Jr c c' τ t Ls' ∧ S4I2k M sem E G F Jr c c' τ t θ' pre' Ls'.tail :=
  proof_i2_same hI2 hI2k hst hlen hpre hkeep

theorem s4DkI2Ok_of (hD : I2DarkOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok_of hD hB

theorem i2_mem_drop {α : Type u} {L : List α} {j : ℕ} {p : α} (h : p ∈ L.drop j) :
    ∃ (k : ℕ) (hk : k < L.length), j ≤ k ∧ L[k] = p :=
  proof_i2_mem_drop h

theorem i2_rtg_map {α β : Type u} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) :=
  proof_i2_rtg_map f h hab

theorem i2_split {α : Type u} (L : List α) (j : ℕ) (hj : j < L.length) :
    L = L.take j ++ L[j] :: L.drop (j + 1) :=
  proof_i2_split L j hj

theorem i2_fixN {t : 𝔸} {e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} {n : 𝔸} (hO : OLOk M sem own G F c τ Jr t e O)
    (hN : NotGiven M sem G F c c' τ Jr t e O n) : O.θ n = n :=
  proof_i2_fixN hO hN

theorem i2_alpha_round (hA : I2AlphaOk sem M own G c τ) {O O' : OLRd M sem E G F c τ Jr}
    (h : OLMvR own O O') {b : 𝔸 × 𝔸} (hb' : b ∈ O'.pre) (hb : b ∈ O.pre) :
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), O.r.2.1.lk.val ℓ = some en →
      O'.r.2.1.lk.val ℓ ≠ some en → O.θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ ℓ' ∈ O.x.pool.lk.dom, (∀ e, O.x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
        O.θ⁻¹ (bdPerm O.pre ℓ') = ℓ) ∧
    ∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), O.r.2.1.th.val a = some en →
      O'.r.2.1.th.val a ≠ some en → O.θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        O.x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ O.θ⁻¹ (bdPerm O.pre a₀) = a :=
  proof_i2_alpha_round hA h hb' hb

theorem i2_alpha_stage (hA : I2AlphaOk sem M own G c τ) {s : 𝔸} {n₀ : ℕ} {t : 𝔸}
    {ot : Option Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ (.thr s n₀) t ot u u' Ls Ls' θ pre gh x r
      l θ' pre' gh' x' r' l') (hn₀ : 0 < n₀) {b : 𝔸 × 𝔸} (hb' : b ∈ pre') (hb : b ∈ pre) :
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), r.2.1.lk.val ℓ = some en →
      r'.2.1.lk.val ℓ ≠ some en → θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ ℓ' ∈ x.pool.lk.dom, (∀ e, x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
        θ⁻¹ (bdPerm pre ℓ') = ℓ) ∧
    ∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), r.2.1.th.val a = some en →
      r'.2.1.th.val a ≠ some en → θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ θ⁻¹ (bdPerm pre a₀) = a :=
  proof_i2_alpha_stage hA ctx hn₀ hb' hb

theorem i2DarkOk (hSt : I3StDarkOk M sem E own G F c τ Jr)
    (hMv : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ) (hA : I2AlphaOk sem M own G c τ) :
    I2DarkOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_i2DarkOk hSt hMv hA

theorem s4DkI2Ok (hSt : I3StDarkOk M sem E own G F c τ Jr)
    (hMv : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ) (hA : I2AlphaOk sem M own G c τ)
    (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok hSt hMv hA hB

end

end SSA.V7f394f5c.SC.Pool
