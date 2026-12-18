module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI6.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI6

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI6
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OwnSided RdL S4I6 S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {β : Type u} [MulAction (FinPerm 𝔸) β]

theorem i6_fmap_real_of_ren {s : Finset 𝔸} {f f' : FMap 𝔸 β} {θ θ' : FinPerm 𝔸}
    (hs : Supports (↑s : Set 𝔸) f) (hag : ∀ a ∈ s, θ' a = θ a) {m : 𝔸}
    (h : (θ • f).val m = (θ' • f').val m) (hne : (θ • f).val m ≠ none) :
    θ'⁻¹ m = θ⁻¹ m ∧ f.val (θ⁻¹ m) = f'.val (θ⁻¹ m) :=
  proof_i6_fmap_real_of_ren hs hag h hne

theorem i6_fmap_ren_of_real {s : Finset 𝔸} {f f' : FMap 𝔸 β} {θ θ' : FinPerm 𝔸}
    (hs : Supports (↑s : Set 𝔸) f) (hag : ∀ a ∈ s, θ' a = θ a) {n : 𝔸} {b : β}
    (h : f.val n = f'.val n) (hb : f.val n = some b) :
    θ' n = θ n ∧ (θ • f).val (θ n) = (θ' • f').val (θ n) :=
  proof_i6_fmap_ren_of_real hs hag h hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
  {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem i6_agree (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) r.2.1.lk ∧ Supports (↑s : Set 𝔸) r.2.1.th ∧
      ∀ a ∈ s, θ' a = θ a :=
  proof_i6_agree hat hθ

theorem i6_own_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × LockE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).lk.val m = some v)
    (hf : v.2.isHeld = false) :
    ∃ (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val m = some (R, .free p) :=
  proof_i6_own_lk hat hv hf

theorem i6_own_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × ThrE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).th.val m = some v) :
    m ∈ x.priv ∧ x.pool.th.val m = some ((bdPerm pre)⁻¹ • v) :=
  proof_i6_own_th hat hv

theorem i6_read_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × LockE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).lk.val m = some v)
    (hf : v.2.isHeld = false) : (θ • r.2.1).lk.val m = some v :=
  proof_i6_read_lk hat hv hf

theorem i6_read_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × ThrE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).th.val m = some v) :
    (θ • r.2.1).th.val m = some v :=
  proof_i6_read_th hat hv

theorem i6_keep_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × LockE (Part 𝔸 W Fml)}
    (hv : (bdPerm pre • x.pool).lk.val m = some v)
    (hv' : (bdPerm pre' • x'.pool).lk.val m = some v) (hf : v.2.isHeld = false) :
    θ'⁻¹ m = θ⁻¹ m ∧ r.2.1.lk.val (θ⁻¹ m) = r'.2.1.lk.val (θ⁻¹ m) ∧
      r.2.1.lk.val (θ⁻¹ m) ≠ none :=
  proof_i6_keep_lk hat hat' hθ hv hv' hf

theorem i6_keep_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × ThrE (Part 𝔸 W Fml)}
    (hv : (bdPerm pre • x.pool).th.val m = some v)
    (hv' : (bdPerm pre' • x'.pool).th.val m = some v) :
    θ'⁻¹ m = θ⁻¹ m ∧ r.2.1.th.val (θ⁻¹ m) = r'.2.1.th.val (θ⁻¹ m) ∧
      r.2.1.th.val (θ⁻¹ m) ≠ none :=
  proof_i6_keep_th hat hat' hθ hv hv'

theorem i6_dich_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × LockE (Part 𝔸 W Fml)}
    (hland : l'.2.1.lk.val m = l.2.1.lk.val m ∨ l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m)
    (hv' : (bdPerm pre' • x'.pool).lk.val m = some v) (hf : v.2.isHeld = false) :
    (bdPerm pre • x.pool).lk.val m = some v ∨
      r.2.1.lk.val (θ'⁻¹ m) ≠ r'.2.1.lk.val (θ'⁻¹ m) :=
  proof_i6_dich_lk hat hat' hθ hland hv' hf

theorem i6_dich_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × ThrE (Part 𝔸 W Fml)}
    (hland : l'.2.1.th.val m = l.2.1.th.val m ∨ l'.2.1.th.val m = (θ' • r'.2.1).th.val m)
    (hv' : (bdPerm pre' • x'.pool).th.val m = some v) :
    (bdPerm pre • x.pool).th.val m = some v ∨
      r.2.1.th.val (θ'⁻¹ m) ≠ r'.2.1.th.val (θ'⁻¹ m) :=
  proof_i6_dich_th hat hat' hθ hland hv'

theorem i6_new_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {n : 𝔸}
    (hne : r.2.1.lk.val n ≠ r'.2.1.lk.val n) (hsome : r'.2.1.lk.val n ≠ none) :
    l'.2.1.lk.val (θ' n) ≠ l.2.1.lk.val (θ' n) ∧
      l'.2.1.lk.val (θ' n) = (θ' • r'.2.1).lk.val (θ' n) :=
  proof_i6_new_lk hat hat' hθ hne hsome

theorem i6_new_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {n : 𝔸}
    (hne : r.2.1.th.val n ≠ r'.2.1.th.val n) (hsome : r'.2.1.th.val n ≠ none) :
    l'.2.1.th.val (θ' n) ≠ l.2.1.th.val (θ' n) ∧
      l'.2.1.th.val (θ' n) = (θ' • r'.2.1).th.val (θ' n) :=
  proof_i6_new_th hat hat' hθ hne hsome

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem i6_chain_lands {α β : Type u} (g : α → 𝔸 → Option β) (t : 𝔸 → Option β)
    {R : α → α → Prop} (hR : ∀ a b, R a b → ∀ m, g b m ≠ g a m → g b m = t m) {a b : α}
    (h : Relation.ReflTransGen R a b) (m : 𝔸) : g b m = g a m ∨ g b m = t m :=
  proof_i6_chain_lands g t hR h m

theorem i6_held_smul (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (π • e).2.isHeld = e.2.isHeld :=
  proof_i6_held_smul π e

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem i6_transfer {Q : Type u} {T T' : Tbl 𝔸 W Fml} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {x x' : LzSt 𝔸 S W Fml Y Q}
    {L L' : List (RdL M sem E G F c τ Jr)}
    (hos : OwnSided M sem E G F Jr c τ θ pre x L) (htr : i6TrL T T' L L')
    (hb : i6Back T T' θ θ' pre pre' x x' L') :
    OwnSided M sem E G F Jr c τ θ' pre' x' L' :=
  proof_i6_transfer hos htr hb

theorem i6_start_ownSided {Q : Type u} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {g : Part 𝔸 W Fml} {q : Q} {sn : Finset 𝔸} {L : List (RdL M sem E G F c τ Jr)} :
    OwnSided M sem E G F Jr c τ θ pre (LzSt.start S Y g q sn) L :=
  proof_i6_start_ownSided

theorem i6_idx {Ls : List (RdL M sem E G F c τ Jr)} (h : S4I6 M sem E G F Jr c τ Ls) (j : ℕ)
    (hj : j < Ls.length) :
    OwnSided M sem E G F Jr c τ Ls[j].2.θ Ls[j].2.pre Ls[j].2.x (Ls.drop (j + 1)) :=
  proof_i6_idx h j hj

theorem i6_of_idx {Ls : List (RdL M sem E G F c τ Jr)}
    (h : ∀ j (hj : j < Ls.length),
      OwnSided M sem E G F Jr c τ Ls[j].2.θ Ls[j].2.pre Ls[j].2.x (Ls.drop (j + 1))) :
    S4I6 M sem E G F Jr c τ Ls :=
  proof_i6_of_idx h

theorem i6_trL_drop {T T' : Tbl 𝔸 W Fml} {Ls Ls' : List (RdL M sem E G F c τ Jr)}
    (hlen : Ls.length ≤ Ls'.length)
    (h : ∀ i (hi : i < Ls.length) (hi' : i < Ls'.length), i6Tr1 T T' Ls[i].2 Ls'[i].2)
    (k : ℕ) : i6TrL T T' (Ls.drop k) (Ls'.drop k) :=
  proof_i6_trL_drop hlen h k

theorem i6_tr1_refl {T : Tbl 𝔸 W Fml} {O : OLRd M sem E G F c τ Jr} : i6Tr1 T T O O :=
  proof_i6_tr1_refl

theorem i6_tr1_st {T T' : Tbl 𝔸 W Fml} {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr}
    (hs : OLSt own s O O') (hT : O.r.2.1.toTbl = T) : i6Tr1 T T' O O' :=
  proof_i6_tr1_st hs hT

theorem i6_tr1_mv (hK : OLKeepMvOk sem M E own G F Jr c τ) {T T' : Tbl 𝔸 W Fml}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Tr1 T T' O O' :=
  proof_i6_tr1_mv hK h hT hT'

theorem i6_tr1_ct (hK : OLKeepMvOk sem M E own G F Jr c τ) {T T' : Tbl 𝔸 W Fml} {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLCt own t O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Tr1 T T' O O' :=
  proof_i6_tr1_ct hK h hT hT'

theorem i6_back_keep {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {G₀ : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F₀ : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F₀ d).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G₀ Rs F₀).Q}
    {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)}
    (hat : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) (hT : r.2.1.toTbl = T) (hT' : r'.2.1.toTbl = T')
    (hlk : ∀ m v, (bdPerm pre' • x'.pool).lk.val m = some v →
      (bdPerm pre • x.pool).lk.val m = some v)
    (hth : ∀ m v, (bdPerm pre' • x'.pool).th.val m = some v →
      (bdPerm pre • x.pool).th.val m = some v) :
    i6Back T T' θ θ' pre pre' x x' L' :=
  proof_i6_back_keep hat hat' hθ hT hT' hlk hth

theorem i6_back_dich {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {G₀ : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F₀ : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F₀ d).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G₀ Rs F₀).Q}
    {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)}
    (hat : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) (hT : r.2.1.toTbl = T) (hT' : r'.2.1.toTbl = T')
    (hll : ∀ m, l'.2.1.lk.val m = l.2.1.lk.val m ∨ l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m)
    (hlt : ∀ m, l'.2.1.th.val m = l.2.1.th.val m ∨ l'.2.1.th.val m = (θ' • r'.2.1).th.val m)
    (hwit : ∀ n, T.lk.val n ≠ T'.lk.val n → T'.lk.val n ≠ none → ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideLk p'.2) n)
    (hwitT : ∀ n, T.th.val n ≠ T'.th.val n → T'.th.val n ≠ none → ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideTh p'.2) n) :
    i6Back T T' θ θ' pre pre' x x' L' :=
  proof_i6_back_dich hat hat' hθ hT hT' hll hlt hwit hwitT

theorem i6_side_new {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') :
    (∀ n, O.r.2.1.lk.val n ≠ O'.r.2.1.lk.val n → O'.r.2.1.lk.val n ≠ none → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') n) ∧
    ∀ n, O.r.2.1.th.val n ≠ O'.r.2.1.th.val n → O'.r.2.1.th.val n ≠ none → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') n :=
  proof_i6_side_new hs

theorem i6_olmv_lands
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O') :
    (∀ m, O'.l.2.1.lk.val m = O.l.2.1.lk.val m ∨
      O'.l.2.1.lk.val m = (O'.θ • O'.r.2.1).lk.val m) ∧
    ∀ m, O'.l.2.1.th.val m = O.l.2.1.th.val m ∨
      O'.l.2.1.th.val m = (O'.θ • O'.r.2.1).th.val m :=
  proof_i6_olmv_lands h

theorem i6_olmvE_own {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O') :
    (∀ m v, (bdPerm O'.pre • O'.x.pool).lk.val m = some v →
      (bdPerm O.pre • O.x.pool).lk.val m = some v) ∧
    ∀ m v, (bdPerm O'.pre • O'.x.pool).th.val m = some v →
      (bdPerm O.pre • O.x.pool).th.val m = some v :=
  proof_i6_olmvE_own h

theorem i6_olmvC_own {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLMvC own t O O') :
    (∀ m v, (bdPerm O'.pre • O'.x.pool).lk.val m = some v →
      (bdPerm O.pre • O.x.pool).lk.val m = some v) ∧
    ∀ m v, (bdPerm O'.pre • O'.x.pool).th.val m = some v →
      (bdPerm O.pre • O.x.pool).th.val m = some v :=
  proof_i6_olmvC_own h

theorem i6_back_st {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)} {s : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Back T T' O.θ O'.θ O.pre O'.pre O.x O'.x L' :=
  proof_i6_back_st hs hT hT'

theorem i6_back_mvE {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Back T T' O.θ O'.θ O.pre O'.pre O.x O'.x L' :=
  proof_i6_back_mvE h hT hT'

theorem i6_back_ct {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)} {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLCt own t O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Back T T' O.θ O'.θ O.pre O'.pre O.x O'.x L' :=
  proof_i6_back_ct h hT hT'

theorem i6_mem_drop {α : Type u} {L : List α} {k i : ℕ} (hk : k ≤ i) (hi : i < L.length) :
    L[i] ∈ L.drop k :=
  proof_i6_mem_drop hk hi

theorem i6_begin_rounds (hK : OLKeepMvOk sem M E own G F Jr c τ) {t : 𝔸}
    {L₀ Lx : List (RdL M sem E G F c τ Jr)} {p p' : RdL M sem E G F c τ Jr}
    {T T' : Tbl 𝔸 W Fml} (hct : OLCt own t p.2 p'.2)
    (hfw : ∀ q ∈ L₀, OLRd.Fwd own q.2)
    (hT : ∀ q ∈ L₀ ++ [p], q.2.r.2.1.toTbl = T) (hT' : ∀ q ∈ L₀ ++ p' :: Lx, q.2.r.2.1.toTbl = T')
    (hx : ∀ q ∈ Lx, ∃ (g : Part 𝔸 W Fml)
      (q₀ : LibSt 𝔸 S W Fml Y (Env.roundEnv M sem E F).Q) (sn : Finset 𝔸),
      q.2.x = LzSt.start S Y g q₀ sn)
    (hI6 : S4I6 M sem E G F Jr c τ (L₀ ++ [p])) :
    S4I6 M sem E G F Jr c τ (L₀ ++ p' :: Lx) ∧
      i6TrL T T' (L₀ ++ [p]).tail (L₀ ++ p' :: Lx).tail :=
  proof_i6_begin_rounds hK hct hfw hT hT' hx hI6

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem i6_stage_back {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ'
      pre' gh' x' r' l')
    (hwit : ∀ (s : 𝔸) (n : ℕ), kd = .thr s n → 0 < n →
      (∀ k, r.2.1.lk.val k ≠ r'.2.1.lk.val k → r'.2.1.lk.val k ≠ none →
        ∃ p' ∈ Ls'.tail, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p'.2) k) ∧
      ∀ k, r.2.1.th.val k ≠ r'.2.1.th.val k → r'.2.1.th.val k ≠ none →
        ∃ p' ∈ Ls'.tail, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p'.2) k) :
    i6Back r.2.1.toTbl r'.2.1.toTbl θ θ' pre pre' x x' Ls'.tail :=
  proof_i6_stage_back ctx hwit

theorem s4DkI6Ok (hK : OLKeepMvOk sem M E own G F Jr c τ) :
    S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI6Ok hK

end

end SSA.V7f394f5c.SC.Pool
