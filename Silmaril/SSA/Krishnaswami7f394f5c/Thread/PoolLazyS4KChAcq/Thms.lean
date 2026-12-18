module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopy.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KChAcq
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem s4ca_take_new {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {lb : SSA.Pool.Lbl 𝔸 W Fml} (hl : IsTake (X := X) (.node lb)) : lb.new = ∅ :=
  proof_s4ca_take_new hl

theorem s4ca_take_plain {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {lb : SSA.Pool.Lbl 𝔸 W Fml} (hl : IsTake (X := X) (.node lb)) : lb.plain :=
  proof_s4ca_take_plain hl

theorem s4ca_move_bare {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (h : Move sem σ g l σ' g') : Move sem (s4caBare σ) g l (s4caBare σ') g' :=
  proof_s4ca_move_bare hl h

theorem s4ca_chain_bare {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') : RawChain sem (s4caBare σ) g (s4caBare σ') g' :=
  proof_s4ca_chain_bare h

theorem s4ca_cut {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {m : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)}
    (h : RawChain sem σ g σ' g') (hm : m ∈ g'.2.2.1.dom) (he : σ.lk.val m = some e) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml X) (g₂ : Part 𝔸 W Fml), RawChain sem σ g σ₂ g₂ ∧
      m ∈ g₂.2.2.1.dom ∧ σ₂.lk.val m = some e :=
  proof_s4ca_cut h hm he

theorem s4ca_acquire {σ : Cfg 𝔸 S W Fml X} {g f gf : Part 𝔸 W Fml} {m : 𝔸} {R : Fml}
    {q : Part 𝔸 W Fml} (hc : m ∈ g.2.2.1.dom) (he : σ.lk.val m = some (R, .free q))
    (hj : Join g f gf) (hfit : Fits sem (s4caBare σ) gf) :
    ∃ (σ₃ : Cfg 𝔸 S W Fml X) (g₃ : Part 𝔸 W Fml), Move sem σ g (.node (.acquire m q)) σ₃ g₃ :=
  proof_s4ca_acquire hc he hj hfit

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem s4ca_bare_fit {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g₀ : Part 𝔸 W Fml}
    (hBJ : BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀) :
    ∃ f gf : Part 𝔸 W Fml, Join (θ⁻¹ • g₀) f gf ∧ Fits sem (s4caBare r.2.1) gf :=
  proof_s4ca_bare_fit hat hBJ

theorem s4ca_real_entry {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} (hl : x.pool.lk.val ℓ = some (R, .free p)) :
    ∃ e' : Fml × LockE (Part 𝔸 W Fml), r.2.1.lk.val (θ⁻¹ (bdPerm pre ℓ)) = some e' ∧
      e' = (θ⁻¹ • bdPerm pre • R, .free (θ⁻¹ • bdPerm pre • p)) :=
  proof_s4ca_real_entry hat hl

theorem s4ChAcqOk {own : W → Finset 𝔸} : S4ChAcqOk (Y := Y) M sem own :=
  proof_s4ChAcqOk

end

end SSA.V7f394f5c.SC.Pool
