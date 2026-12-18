module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDesB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem fty2_markHeld_join {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : ∀ m ∈ H, e.2.2.1.val m = none) : Join (markHeld H a) e (markHeld H b) :=
  proof_fty2_markHeld_join h he

theorem fty2_unmark_at {c : LCell Fml} {y z : Option (LCell Fml)}
    (h : OJoin (some (c.setHeld true)) y z) (hc : c.held = false) :
    ∃ e : LCell Fml, z = some e ∧ e.held = true ∧ OJoin (some c) y (some (e.setHeld false)) :=
  proof_fty2_unmark_at h hc

theorem fty2_unmark {H : Finset 𝔸} {a b w : FMap 𝔸 (LCell Fml)}
    (h : Join (a.mapOn H fun c => c.setHeld true) b w)
    (hH : ∀ m ∈ H, ∃ c, a.val m = some c ∧ c.held = false) :
    Join a b (w.mapOn H fun c => c.setHeld false) ∧
      (w.mapOn H fun c => c.setHeld false).mapOn H (fun c => c.setHeld true) = w :=
  proof_fty2_unmark h hH

theorem fty2_take_prod {P H : Finset 𝔸} {A r w : Part 𝔸 W Fml}
    (h : Join (markHeld H (stripTok P A)) r w) (hr : Disjoint (tkn r) P) (hHP : Disjoint H P)
    (hH : ∀ m ∈ H, ∃ c, A.2.2.1.val m = some c ∧ c.held = false) :
    ∃ xg : Part 𝔸 W Fml, Join A r xg ∧ markHeld H (stripTok P xg) = w :=
  proof_fty2_take_prod h hr hHP hH

theorem fty2_shown_split {P H : Finset 𝔸} {A g : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml}
    (h : Join A (cell W n c) g) (hnP : n ∉ P) (hnH : n ∉ H) :
    Join (markHeld H (stripTok P A)) (cell W n c) (markHeld H (stripTok P g)) :=
  proof_fty2_shown_split h hnP hnH

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fty2_fix {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh y (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl y))
    {s ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p₀ : Part 𝔸 W Fml} {R : Fml}
    (hs : ρ.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    bdPerm pre (θ ℓ) = θ ℓ ∧ ((bdPerm pre)⁻¹ * θ) ℓ = θ ℓ ∧ θ ℓ ∈ tkn y.prod ∧
      y.pool.pool.val (((bdPerm pre)⁻¹ * θ) s) = some (Tree.node ⟨.inr .destroy, θ ℓ⟩
        (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
        ((bdPerm pre)⁻¹ * θ) • p) :=
  proof_fty2_fix hat hs hj

end

end SSA.V76b54c82.SC.Pool
