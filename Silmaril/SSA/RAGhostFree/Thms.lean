module

public import Silmaril.SSA.RAGhostFree.Defs
import Silmaril.SSA.Krishnaswami7f394f5c.RA.AdequacyRuns.Thms
import Silmaril.Proofs.SSA.RAGhostFree.Exits

/-!
# All-rule closed triples on the ghost-free non-atomic RA machine

Silmaril composes Neel Krishnaswami's standard adequacy, ghost erasure
and relabeling proofs. See the [guide](../../../docs/ssa/ssa-v2/comparisons/ra-ghost-free.md).
-/

public section
namespace SSA.RAGhostFree

open Designated Designated.Ref Designated.SC
open Designated.SC.Std (model thr specs ax)
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref (CDerOn CRule)
open Nom SepAlg RAV
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {A : Std.sigD16.Ty}
  {r : CTm (thr N) [] .nil (.arr A) .reg} {P : CAssn (thr N) []}
  {Q : CAssn (thr N) [A]} {φ : Fx} {ε : (eff N).E []} {Pre : Set (Heap N)}
  {Rl : Bool → CRule → Prop}

/-- Lifting any admitted heap supplies an actual current view and owned history. -/
theorem upPre_nonempty : ((over N).upPre Pre).Nonempty ↔ Pre.Nonempty :=
  ⟨fun ⟨(_, p), h, _⟩ => ⟨(over N).erase p, h⟩, fun ⟨w, h⟩ =>
    ⟨((over N).vlift w, (over N).lift w), ((over N).erase_lift w).symm ▸ h, (over N).cur_lift w⟩⟩

/-- Partial correctness of the erased program, at any selection of rules. -/
theorem run_triple
    (h : CDerOn (specs N).lift (eff N) (ax N) Rl (.reg .part (.arr A Q φ) r P ε)) (hp : Pre ⊆ entries P) :
    RPoolTripleV (mach N) (target r) ((over N).upPre Pre)
      (plusR ((over N).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (RelabelSound.ETm.poolTripleV_den₀_iff (T := thr N) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).1
    ((V7f394f5c.RAV.run_triple_std h hp).erases Vff77e904.RAV.overT_rstutters (CTm.perases_erased r PUnit.unit))

/-- Returning the full obligation separately gives total correctness at the residual post. -/
theorem run_tripleTotal
    (h : CDerOn (specs N).lift (eff N) (ax N) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr N) [A] ⊤ ∅).star Q) φ) r P ε))
    (hp : Pre ⊆ entries P) :
    RPoolTripleTotalV (mach N) (target r) ((over N).upPre Pre)
      (plusR ((over N).upQ (fun _ => exitPostT Q) ∅)) :=
  (RelabelSound.ETm.poolTripleTotalV_den₀_iff (T := thr N) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).1
    ((V7f394f5c.RAV.run_tripleTotal_std h hp).erases Vff77e904.RAV.overT_rstutters (CTm.perases_erased r PUnit.unit))

variable {V : RA.View N} {p g m : Mem N}

/-- At one admitted start, both pools are fault-free and have the same ordinary RA outcomes. -/
theorem outcomes
    (h : CDerOn (specs N).lift (eff N) (ax N) Rl (.reg .part (.arr A Q φ) r P ε))
    (hp : (V, p) ∈ (over N).upPre (entries P)) (hj : Join p g m) :
    ¬ RPoolFaults (overT N).MR (source r, Views.init V) m ∧
    outR (overT N).MR (source r, Views.init V) m = outR (mach N) (target r, Views.init V) m ∧
      ¬ RPoolFaults (mach N) (target r, Views.init V) m :=
  let safe := (V7f394f5c.RAV.run_triple_std h (Pre := entries P) (fun _ hw => hw) V p g m hp hj).1
  ⟨safe, Proofs.outcomes safe⟩

/-- Matching exits also preserve the main view in the nominal result. -/
theorem exits_iff
    (h : CDerOn (specs N).lift (eff N) (ax N) Rl (.reg .part (.arr A Q φ) r P ε))
    (hp : (V, p) ∈ (over N).upPre (entries P)) (hj : Join p g m)
    (z : Res N ((model N).ty A × RA.View N × Mem N)) :
    (∃ B x U w, RPoolExitsV (overT N).MR (source r, Views.init V) m B x U w ∧ Res.mk B (x, U, w) = z) ↔
    (∃ B x U w, RPoolExitsV (mach N) (target r, Views.init V) m B x U w ∧ Res.mk B (x, U, w) = z) :=
  Proofs.exits (outcomes h hp hj).1 z

end SSA.RAGhostFree
