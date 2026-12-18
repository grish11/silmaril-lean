module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI5.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI5

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI5
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (RdL S4K)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem i5_tact_lk {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g lab T' g') {m : 𝔸} (hne : T'.lk.val m ≠ T.lk.val m) {R : Fml}
    {p : Part 𝔸 W Fml} (he : T'.lk.val m = some (R, .free p)) : supp (𝔸 := 𝔸) p ⊆ lab.names :=
  proof_i5_tact_lk h hne he

theorem i5_tact_th {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g lab T' g') {m : 𝔸} (hne : T'.th.val m ≠ T.th.val m) {Q : Fml}
    {p : Part 𝔸 W Fml} (he : T'.th.val m = some (Q, .stopped p)) :
    supp (𝔸 := 𝔸) p ⊆ lab.names :=
  proof_i5_tact_th h hne he

theorem i5_move_lk {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lz σ' g') {m : 𝔸} (hne : σ'.lk.val m ≠ σ.lk.val m) {R : Fml}
    {p : Part 𝔸 W Fml} (he : σ'.lk.val m = some (R, .free p)) : supp (𝔸 := 𝔸) p ⊆ lz.names :=
  proof_i5_move_lk h hne he

theorem i5_move_th {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lz σ' g') {m : 𝔸} (hne : σ'.th.val m ≠ σ.th.val m) {Q : Fml}
    {p : Part 𝔸 W Fml} (he : σ'.th.val m = some (Q, .stopped p)) :
    supp (𝔸 := 𝔸) p ⊆ lz.names :=
  proof_i5_move_th h hne he

theorem i5_chain {α β : Type*} {Rel : α → α → Prop} (f : α → Option β) (P : β → Prop)
    (hR : ∀ a b, Rel a b → f b ≠ f a → ∀ v, f b = some v → P v) {a b : α}
    (h : Relation.ReflTransGen Rel a b) : f b ≠ f a → ∀ v, f b = some v → P v :=
  proof_i5_chain f P hR h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸} {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem i5_lk_supp (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : r.2.1.lk.val ℓ = some e) :
    ∃ s : Finset 𝔸, s ⊆ r.1 ∧ ℓ ∈ s ∧ Supports (↑s : Set 𝔸) e ∧ ∀ a ∈ s, θ a ∈ l.1 :=
  proof_i5_lk_supp hat he

theorem i5_th_supp (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (he : r.2.1.th.val a = some e) :
    ∃ s : Finset 𝔸, s ⊆ r.1 ∧ a ∈ s ∧ Supports (↑s : Set 𝔸) e ∧ ∀ b ∈ s, θ b ∈ l.1 :=
  proof_i5_th_supp hat he

theorem i5_lk_same (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hag : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {σ' : Cfg 𝔸 S W Fml Zr} {ℓ : 𝔸}
    {ε : Fml × LockE (Part 𝔸 W Fml)} (h1 : (θ • r.2.1).lk.val (θ' ℓ) = some ε)
    (h2 : (θ' • σ').lk.val (θ' ℓ) = some ε) : r.2.1.lk.val ℓ = σ'.lk.val ℓ :=
  proof_i5_lk_same hat hag h1 h2

theorem i5_th_same (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hag : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {σ' : Cfg 𝔸 S W Fml Zr} {ℓ : 𝔸}
    {ε : Fml × ThrE (Part 𝔸 W Fml)} (h1 : (θ • r.2.1).th.val (θ' ℓ) = some ε)
    (h2 : (θ' • σ').th.val (θ' ℓ) = some ε) : r.2.1.th.val ℓ = σ'.th.val ℓ :=
  proof_i5_th_same hat hag h1 h2

theorem i5_lk_after (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} (he : r.2.1.lk.val ℓ = some (R, .free p)) :
    (∃ ℓ₀ ∈ x.pool.lk.dom, bdPerm pre ℓ₀ = θ ℓ ∧
      ∀ e₀, x.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) ∨
    l.2.1.lk.val (θ ℓ) = (θ • r.2.1).lk.val (θ ℓ) :=
  proof_i5_lk_after hat he

theorem i5_th_after (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸} {Q : Fml}
    {p : Part 𝔸 W Fml} (he : r.2.1.th.val a = some (Q, .stopped p)) :
    (∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
      x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre a₀ = θ a) ∨
    l.2.1.th.val (θ a) = (θ • r.2.1).th.val (θ a) :=
  proof_i5_th_after hat he

theorem i5_lk_before (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    (hnp : m ∉ x.priv) {R : Fml} {p : Part 𝔸 W Fml}
    (hl : l.2.1.lk.val m = some (R, .free p)) :
    (θ • r.2.1).lk.val m = l.2.1.lk.val m ∧
      ∀ (ℓ₀ : 𝔸) (R₀ : Fml) (p₀ : Part 𝔸 W Fml), x.pool.lk.val ℓ₀ = some (R₀, .free p₀) →
        bdPerm pre ℓ₀ ≠ m :=
  proof_i5_lk_before hat hnp hl

theorem i5_th_before (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    (hnp : m ∉ x.priv) {Q : Fml} {p : Part 𝔸 W Fml}
    (hl : l.2.1.th.val m = some (Q, .stopped p)) :
    (θ • r.2.1).th.val m = l.2.1.th.val m ∧
      ∀ (a₀ : 𝔸) (Q₀ : Fml) (p₀ : Part 𝔸 W Fml), x.pool.th.val a₀ = some (Q₀, .stopped p₀) →
        bdPerm pre a₀ ≠ m :=
  proof_i5_th_before hat hnp hl

theorem i5_free_mono {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸}
    {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : (Env.goOn M sem E F d).move q B N lb acc q') : q'.2.2.free ⊆ q.2.2.free :=
  proof_i5_free_mono h

theorem i5_free_of {D D' : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' (D', σr', q') l')
    (hmv : (Env.goOn M sem E F d).move q B N lb acc q') {n : 𝔸}
    (hn : θ' n ∈ x'.env.free) (hθ : θ' n = θ n) : θ n ∈ x.env.free :=
  proof_i5_free_of hat hat' hmv hn hθ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem i5_st_side_lk {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') {ℓ : 𝔸}
    (hne : O.r.2.1.lk.val ℓ ≠ O'.r.2.1.lk.val ℓ) {e : Fml × LockE (Part 𝔸 W Fml)}
    (he : O'.r.2.1.lk.val ℓ = some e) : (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') ℓ :=
  proof_i5_st_side_lk hs hne he

theorem i5_st_side_th {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') {a : 𝔸}
    (hne : O.r.2.1.th.val a ≠ O'.r.2.1.th.val a) {e : Fml × ThrE (Part 𝔸 W Fml)}
    (he : O'.r.2.1.th.val a = some e) : (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') a :=
  proof_i5_st_side_th hs hne he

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

theorem i5_keep_lk (hK : OLKeepMvOk sem M E own G F Jr c τ) {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (hlink : I5Link own t O O') {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : O.r.2.1.lk.val ℓ = some e)
    (he' : O'.r.2.1.lk.val ℓ = some e) (hside : (SSA.V76b54c82.SC.Pool.OLRd.SideLk O) ℓ) : (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') ℓ :=
  proof_i5_keep_lk hK hlink he he' hside

theorem i5_keep_th (hK : OLKeepMvOk sem M E own G F Jr c τ) {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (hlink : I5Link own t O O') {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (he : O.r.2.1.th.val a = some e)
    (he' : O'.r.2.1.th.val a = some e) (hside : (SSA.V76b54c82.SC.Pool.OLRd.SideTh O) a) : (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') a :=
  proof_i5_keep_th hK hlink he he' hside

theorem i5_head_get {α : Type*} {L : List α} (h : 0 < L.length) : L[0] ∈ L.head? :=
  proof_i5_head_get h

theorem i5_heads {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') :
    ∃ p p' : RdL M sem E G F c τ Jr, p ∈ Ls.head? ∧ p' ∈ Ls'.head? ∧ I5Link own t p.2 p'.2 ∧
      (kd = .ret → p' = p) ∧ ∀ s, kd = .thr s 0 → OLSt own s p.2 p'.2 :=
  proof_i5_heads ctx

theorem i5_lk_part (hK : OLKeepMvOk sem M E own G F Jr c τ) {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') :
    ∀ (ℓ n : 𝔸), ∀ e, r'.2.1.lk.val ℓ = some e →
      n ∈ supp (𝔸 := 𝔸) e.2.part → θ' n ∈ x'.env.free →
      (∃ p ∈ Ls'.head?, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) ℓ) ∨
      ∃ ℓ₀ ∈ x'.pool.lk.dom, bdPerm pre' ℓ₀ = θ' ℓ ∧
        ∀ e₀, x'.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false :=
  proof_i5_lk_part hK ctx

theorem i5_th_part (hK : OLKeepMvOk sem M E own G F Jr c τ) {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') :
    ∀ (a n : 𝔸), ∀ e, r'.2.1.th.val a = some e →
      n ∈ supp (𝔸 := 𝔸) e.2.part → θ' n ∈ x'.env.free →
      (∃ p ∈ Ls'.head?, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a) ∨
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        x'.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre' a₀ = θ' a :=
  proof_i5_th_part hK ctx

theorem s4DkI5Ok (hK : OLKeepMvOk sem M E own G F Jr c τ) :
    S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI5Ok hK

end

end SSA.V7f394f5c.SC.Pool
