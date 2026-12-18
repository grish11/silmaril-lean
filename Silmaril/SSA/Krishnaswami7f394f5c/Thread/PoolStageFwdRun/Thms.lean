module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdOut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwdRun.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwdRun

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwdRun
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs lzOf)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82 (Sys.Fut)
open _root_.SSA.V76b54c82.SC.Pool (LzInv RealTrOk goBQ goFQ lzBQ lzFQ sfwKeep)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {E : SSA.Pool.Env 𝔸 W Fml Y}
  [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
  {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem FwdAtW.atBot (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hb : r.2.1.AtBot) :
    l.2.1.AtBot :=
  FwdAtW.proof_atBot hw hb

theorem FwdAtW.lzFQ (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) (b : Bool) :
    lzFQ F (l.1, l.2.1, (l.2.2, b)) :=
  FwdAtW.proof_lzFQ hFeq hw hF b

theorem FwdAtW.lzBQ (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hb : r.2.2.1.AtBot ∨ r.2.2.2.2.pool.AtBot) (b : Bool) : lzBQ (l.1, l.2.1, (l.2.2, b)) :=
  FwdAtW.proof_lzBQ hw hb b

theorem FwdAtW.lzInv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) :
    G ⊆ l.1 ∧ LzInv F G (lzOf l.2.2) :=
  FwdAtW.proof_lzInv hFeq hw hF

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

variable {τ : A → X} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem fwd_lazy_fut
    {R : FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q → Prop}
    (hat : ∀ θ pre gh x r l, R θ pre gh x r l →
      FwdAt M sem E own G Rs F (Sum.map id τ) d θ pre gh x r l)
    (hstep : ∀ θ pre gh x r r' l, R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F d)).step r r' → SafeActs M l.2.1 →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre gh' x r' l')
    (hmove : ∀ θ pre gh x r r' l (acc : Bool), R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F d)).move r acc r' →
      (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p) →
      r'.2.2.1.out = FMap.empty →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty) →
      (r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
        (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
        Relation.ReflTransGen
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre' gh' x' r' l')
    (hcont : FwdContInlOk M sem τ d)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {l₀ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q}
    (hsafe : ∀ l, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach l₀ l → SafeActs M l.2.1)
    {P : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Env.goOn M sem E F d).gate fun x => F x.2.2.env).Q → Prop}
    {θ₀ : FinPerm 𝔸} {pre₀ : List (𝔸 × 𝔸)} {gh₀ : BkGh 𝔸}
    {x₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r₀ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q}
    (h0 : R θ₀ pre₀ gh₀ x₀ r₀ l₀)
    (hfut : (Sys.Fut (sfwKeep ((sys M sem ((Env.goOn M sem E F d).gate fun x => F x.2.2.env)).into P)
      fun v v' => RealTrOk Jr (v.1, v.2.1, v.2.2.1) (v'.1, v'.2.1, v'.2.2.1))) (goFQ F) goBQ
        (r₀.1, r₀.2.1, (r₀.2.2, false))) :
    (Sys.Fut (sys M sem ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env))) (lzFQ F) lzBQ
      (l₀.1, l₀.2.1, (l₀.2.2, false)) :=
  proof_fwd_lazy_fut hat hstep hmove hcont hFeq hstuck hsafe h0 hfut

end

end SSA.V7f394f5c.SC.Pool
