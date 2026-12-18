module

public import Silmaril.SSA.RAGhostFree.Defs

/-! Compose Neel Krishnaswami's RA ghost erasure and restriction to base actions. -/

public section
namespace SSA.RAGhostFree.Proofs

open Designated Designated.Ref Designated.SC
open Designated.SC.Std (model thr)
open Nom SepAlg RAV
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {A : Std.sigD16.Ty}
  {r : CTm (thr N) [] .nil (.arr A) .reg} {vs : Views N} {m : Mem N}

theorem outcomes (safe : ¬ RPoolFaults (overT N).MR (source r, vs) m) :
    outR (overT N).MR (source r, vs) m = outR (mach N) (target r, vs) m ∧
      ¬ RPoolFaults (mach N) (target r, vs) m := by
  obtain ⟨e, h⟩ := outR_eq_of_perases (overT N).equivariant Vff77e904.RAV.overT_rstutters
    (CTm.perases_erased r PUnit.unit) vs safe
  exact ⟨e.trans (RelabelSound.ETm.outR_den₀ (T := thr N) r.erased _
    RelabelSound.RAV.overT_restrict_ghostIncl vs m), fun f => h
    ((RelabelSound.ETm.faults_den₀_iff (T := thr N) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).2 f)⟩

-- Ghost erasure can change the representative. Restricting the action
-- signature then preserves the result, view, memory and binders literally.
theorem exits (safe : ¬ RPoolFaults (overT N).MR (source r, vs) m)
    (z : Res N ((model N).ty A × RA.View N × Mem N)) :
    (∃ B x V w, RPoolExitsV (overT N).MR (source r, vs) m B x V w ∧ Res.mk B (x, V, w) = z) ↔
    (∃ B x V w, RPoolExitsV (mach N) (target r, vs) m B x V w ∧ Res.mk B (x, V, w) = z) := by
  let γ := (model N).cenv .nil (PUnit.unit : (model N).env [])
  let middle := St.init (r.erased.tree (thr N) γ)
  have rel : RErases (model N).toInterpretation.IsGhost (source r, vs) (middle, vs) :=
    ⟨CTm.perases_erased r PUnit.unit, Views.Same.refl vs⟩
  have restrictExit {B x V w} :
      RPoolExitsV (overT N).MR (middle, vs) m B x V w ↔
        RPoolExitsV (mach N) (target r, vs) m B x V w :=
    RelabelSound.ETm.exitsV_den₀_iff (T := thr N) r.erased γ RelabelSound.RAV.overT_restrict_ghostIncl
  constructor
  · rintro ⟨_, _, _, _, h, e⟩
    obtain ⟨B, x, V, w, hex, he⟩ :=
      RErases.exitsV_right (overT N).equivariant Vff77e904.RAV.overT_rstutters rel h
    exact ⟨B, x, V, w, restrictExit.mp hex, he.symm.trans e⟩
  · rintro ⟨_, _, _, _, h, e⟩
    obtain ⟨B, x, V, w, hex, he⟩ :=
      RErases.exitsV_left (overT N).equivariant Vff77e904.RAV.overT_rstutters rel safe (restrictExit.mpr h)
    exact ⟨B, x, V, w, hex, he.symm.trans e⟩

end SSA.RAGhostFree.Proofs
