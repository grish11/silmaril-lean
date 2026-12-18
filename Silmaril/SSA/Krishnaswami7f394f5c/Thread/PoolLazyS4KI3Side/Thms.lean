module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Side

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3Side
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn sdSys)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem i3s_chRel {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) :
    ChRel θ⁻¹ l.2.1.toTbl r.2.1.toTbl :=
  proof_i3s_chRel hat

theorem i3s_emove {L : SSA.Pool.Env 𝔸 W Fml X} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
    {q q' : L.Q} {acc : Bool} (h : (sys M sem L).move (D, σ, q) acc (D', σ', q')) :
    ∃ lb : MvLbl 𝔸 W Fml X, Move sem σ (L.part q) lb σ' (L.part q') ∧
      Fits sem σ' (L.part q') :=
  proof_i3s_emove h

theorem i3s_move_lk {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lb : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lb σ' g') {m : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (he : σ.lk.val m = some (R, .free r)) (hne : σ'.lk.val m ≠ σ.lk.val m) :
    lb = .node (.acquire m r) ∨ lb = .node (.destroy m r) :=
  proof_i3s_move_lk h he hne

theorem i3s_tact_th {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {a : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml}
    (he : T.th.val a = some (Q, .stopped p)) (hne : T'.th.val a ≠ T.th.val a) :
    l = .join a p ∨ p = emp :=
  proof_i3s_tact_th h he hne

theorem i3s_move_th {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lb : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lb σ' g') {a : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml}
    (he : σ.th.val a = some (Q, .stopped p)) (hne : σ'.th.val a ≠ σ.th.val a) :
    lb = .node (.join a p) ∨ p = emp :=
  proof_i3s_move_th h he hne

theorem i3s_rtg_acc {L : SSA.Pool.Env 𝔸 W Fml X}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => (sdSys M sem L).move a false b) v w) :
    Relation.ReflTransGen (fun a b => ∃ acc, (sdSys M sem L).move a acc b) v w :=
  proof_i3s_rtg_acc h

theorem i3s_first_lk {L : SSA.Pool.Env 𝔸 W Fml X} (n m : 𝔸)
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => ∃ acc, (sdSys M sem L).move a acc b) v w)
    (hin : m ∈ v.2.1) :
    (m ∈ w.2.1 ∧ w.1.2.1.lk.val m = v.1.2.1.lk.val m) ∨
      ∃ a b acc, (sdDark M sem L n).Reach v a ∧ m ∈ a.2.1 ∧
        a.1.2.1.lk.val m = v.1.2.1.lk.val m ∧ (sdSys M sem L).move a acc b ∧
        b.1.2.1.lk.val m ≠ a.1.2.1.lk.val m :=
  proof_i3s_first_lk n m h hin

theorem i3s_first_th {L : SSA.Pool.Env 𝔸 W Fml X} (n m : 𝔸)
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => ∃ acc, (sdSys M sem L).move a acc b) v w)
    (hin : m ∈ v.2.2) :
    (m ∈ w.2.2 ∧ w.1.2.1.th.val m = v.1.2.1.th.val m) ∨
      ∃ a b acc, (sdDark M sem L n).Reach v a ∧ m ∈ a.2.2 ∧
        a.1.2.1.th.val m = v.1.2.1.th.val m ∧ (sdSys M sem L).move a acc b ∧
        b.1.2.1.th.val m ≠ a.1.2.1.th.val m :=
  proof_i3s_first_th n m h hin

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem i3MvSideOk : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_i3MvSideOk

end

end SSA.V7f394f5c.SC.Pool
