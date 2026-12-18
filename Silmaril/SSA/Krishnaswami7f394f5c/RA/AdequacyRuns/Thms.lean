module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.AdequacyRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.LevelEnds.Thms

/- Neel Krishnaswami · SSA-v2 · RA/AdequacyRuns
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.RAV

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (thr specs specs_valid poolEqRuns ax model not_blocked)
open Vff77e904.SC.Std (eff)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open V5f8fd950.Ref (scTotCl)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem run_tripleTotal_std {Rl : Bool → CRule → Prop}
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  SSA.V029ee33c.RAV.run_tripleTotal_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h hPre

theorem run_triple_std {Rl : Bool → CRule → Prop}
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  SSA.V029ee33c.RAV.run_triple_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h hPre

end SSA.V7f394f5c.RAV

namespace SSA.V7f394f5c.RAV

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (thr specs specs_valid poolEqRuns ax model not_blocked)
open Vff77e904.SC.Std (eff)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem run_tripleTotal_std_lvl {Rl : Bool → CRule → Prop}
    (hRT : ¬ Rl false .roInvTot)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  SSA.V029ee33c.RAV.run_tripleTotal_std_lvl (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h hPre

end SSA.V7f394f5c.RAV
