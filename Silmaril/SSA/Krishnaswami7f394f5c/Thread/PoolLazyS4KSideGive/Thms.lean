module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHyp.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideGive.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideGive

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KSideGive
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem ssg_step_tbl {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hne : σ'.out ≠ σ.out) : σ'.toTbl = σ.toTbl :=
  proof_ssg_step_tbl h hne

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem ssg_tbl {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls.head?) : p.2.r.2.1.toTbl = r.2.1.toTbl :=
  proof_ssg_tbl hFr hp

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem ssg_acquire {σ : Cfg 𝔸 S W Fml X} {g z p₀ : Part 𝔸 W Fml} {m : 𝔸} {cm : LCell Fml}
    {Rm : Fml} {rm : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) (hh : cm.held = false)
    (hj : Join p₀ (cell W m cm) g) (hl : σ.lk.val m = some (Rm, .free rm)) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (g' : Part 𝔸 W Fml),
      Move sem σ g (.node (.acquire m rm)) σ' g' ∧ Fits sem σ' g' :=
  proof_ssg_acquire hF hh hj hl

theorem ssg_destroy {σ : Cfg 𝔸 S W Fml X} {g z p₀ : Part 𝔸 W Fml} {m : 𝔸} {R Rm : Fml}
    {rm : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (hj : Join p₀ (cell W m (LCell.full false R)) g) (hl : σ.lk.val m = some (Rm, .free rm)) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (g' : Part 𝔸 W Fml),
      Move sem σ g (.node (.destroy m rm)) σ' g' ∧ Fits sem σ' g' :=
  proof_ssg_destroy hF hj hl

theorem ssg_join {σ : Cfg 𝔸 S W Fml X} {g z p₀ pq : Part 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml}
    (hF : FitsAt sem σ g z) (hj : Join p₀ (hdl W a Q) g)
    (ha : σ.th.val a = some (Q', .stopped pq)) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (g' : Part 𝔸 W Fml),
      Move sem σ g (.node (.join a pq)) σ' g' ∧ Fits sem σ' g' :=
  proof_ssg_join hF hj ha

theorem ssg_disj {r : Part 𝔸 W Fml} {θ θp : FinPerm 𝔸} {V : Finset 𝔸}
    (hng : ∀ m, θ m ∈ V → θp m ∉ supp (𝔸 := 𝔸) (θp • r)) :
    Disjoint (supp (𝔸 := 𝔸) (θ • r)) V :=
  proof_ssg_disj hng

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem s4SideGiveOk_of (hT : S4SideTokOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4SideGiveOk_of hT

end

end SSA.V7f394f5c.SC.Pool
