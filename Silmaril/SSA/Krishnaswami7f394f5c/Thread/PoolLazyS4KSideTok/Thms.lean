module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KContGive.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KNoStop.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideGive.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideTok

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KSideTok
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem fst_sub_mono {a b e c d f : Part 𝔸 W Fml} (he : Join a b e) (hf : Join c d f)
    (hac : Sub a c) (hbd : Sub b d) : Sub e f :=
  proof_fst_sub_mono he hf hac hbd

theorem fst_sub_cell {a c : Part 𝔸 W Fml} (h : Sub a c) {k : 𝔸} (hk : k ∈ a.2.2.1.dom) :
    k ∈ c.2.2.1.dom :=
  proof_fst_sub_cell h hk

theorem fst_sub_hdl {a c : Part 𝔸 W Fml} (h : Sub a c) {k : 𝔸} (hk : k ∈ a.2.1.dom) :
    k ∈ c.2.1.dom :=
  proof_fst_sub_hdl h hk

theorem fst_sub_full {a c : Part 𝔸 W Fml} (h : Sub a c) {k : 𝔸} {cl : LCell Fml}
    (hk : a.2.2.1.val k = some cl) (hq : cl.q = 1) : c.2.2.1.val k = some cl :=
  proof_fst_sub_full h hk hq

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem fwdW_pre_nil (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml}
    {sn : Finset 𝔸} (hx : x = LzSt.start S Y g x.env sn) : pre = [] :=
  proof_fwdW_pre_nil hat hx

theorem fwdW_lib (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    θ • (Env.liberal M sem E F).part r.2.2.2.2 = (Env.liberal M sem E F).part x.env :=
  proof_fwdW_lib hat

theorem fwdW_prod_sub (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Sub ((bdPerm pre)⁻¹ • θ • r.2.2.2.1) x.prod :=
  proof_fwdW_prod_sub hat

theorem fwdW_tkn_fix (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    (hk : k ∈ tkn x.prod) : bdPerm pre k = k :=
  proof_fwdW_tkn_fix hat hk

theorem fwdW_back_eq (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    (hk : (bdPerm pre)⁻¹ m ∈ tkn x.prod) : (bdPerm pre)⁻¹ m = m :=
  proof_fwdW_back_eq hat hk

theorem fwdW_cell (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (hn : n ∈ r.2.2.2.1.2.2.1.dom) : θ n ∈ x.prod.2.2.1.dom :=
  proof_fwdW_cell hat hn

theorem fwdW_hdl (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (hn : n ∈ r.2.2.2.1.2.1.dom) : θ n ∈ x.prod.2.1.dom :=
  proof_fwdW_hdl hat hn

theorem fwdW_full (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    {cl : LCell Fml} (hn : r.2.2.2.1.2.2.1.val n = some cl) (hq : cl.q = 1) :
    ∃ cl' : LCell Fml, x.prod.2.2.1.val (θ n) = some cl' ∧ cl'.q = 1 ∧ cl'.held = cl.held :=
  proof_fwdW_full hat hn hq

theorem fwdW_priv_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    (hk : k ∈ l.2.1.lk.dom) : k ∉ x.priv :=
  proof_fwdW_priv_lk hat hk

theorem fwdW_priv_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    (hk : k ∈ l.2.1.th.dom) : k ∉ x.priv :=
  proof_fwdW_priv_th hat hk

theorem fwdW_shown_unheld (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {k : 𝔸}
    {R : Fml} {r' : Part 𝔸 W Fml} (hl : l.2.1.lk.val k = some (R, .free r')) {c : LCell Fml}
    (hc : (shown x).2.2.1.val k = some c) : c.held = false :=
  proof_fwdW_shown_unheld hat hl hc

theorem fwdW_side_acquire (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (hn : n ∈ r.2.2.2.1.2.2.1.dom) {R : Fml} {r' : Part 𝔸 W Fml}
    (hl : l.2.1.lk.val (θ n) = some (R, .free r')) :
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧
      Join p₀ (cell W (θ n) cl) (shown x) :=
  proof_fwdW_side_acquire hat hn hl

theorem fwdW_side_destroy (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    {R₀ : Fml} (hn : r.2.2.2.1.2.2.1.val n = some (LCell.full false R₀)) {R : Fml}
    {r' : Part 𝔸 W Fml} (hl : l.2.1.lk.val (θ n) = some (R, .free r')) :
    ∃ (R' : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W (θ n) (LCell.full false R')) (shown x) :=
  proof_fwdW_side_destroy hat hn hl

theorem fwdW_side_join (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    (ha : a ∈ r.2.2.2.1.2.1.dom) (hth : θ a ∈ l.2.1.th.dom) :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W (θ a) Q) (shown x) :=
  proof_fwdW_side_join hat ha hth

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem stk_eact_destroy {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.destroy n r) T' g') :
    ∃ R, g.2.2.1.val n = some (LCell.full false R) :=
  proof_stk_eact_destroy h

theorem stk_eact_join {T T' : Tbl 𝔸 W Fml} {g g' pq : Part 𝔸 W Fml} {a : 𝔸}
    (h : EAct sem T g (.join a pq) T' g') : a ∈ g.2.1.dom :=
  proof_stk_eact_join h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem s4SideTokOk : S4SideTokOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4SideTokOk

theorem s4SideGiveOk : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4SideGiveOk

theorem s4MoveHypOk : S4MoveHypOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4MoveHypOk

end

end SSA.V7f394f5c.SC.Pool
