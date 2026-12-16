module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Correspondence
public import Silmaril.SSA.SeparationInstitution.Native.Machine
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms
import Silmaril.Proofs.SSA.SeparationInstitution.Native.Concurrent

/-! # From source derivations to institutional validity and scheduled executions -/

public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {E : CEffAlg T}

theorem valid_iff (Es : EffSem I) (j : CJudg T E) : Valid Es j ↔ j.Valid Es :=
  Proofs.SSA.SeparationInstitution.Native.valid_iff Es j

theorem frame_formula_iff (m : Mode) (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg)
    (P F : CAssn T Γ) :
    Native.Valid (regions (.safety m)) (Native.framed P.sat r L.at F.sat) ↔
      Region m (L.star F) r (P.star F) :=
  Proofs.SSA.SeparationInstitution.Native.frame_formula_iff m L r P F

/-- For the standard interpretation of effects, omitting just the two
effect-transfer rules needs no equality assumptions. -/
theorem valid_std {Sg : Specs I} {Ax : CAx T} {R : CRule → Prop} {j : CJudg T E}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hr : ¬ R .eqEffectReg) (ht : ¬ R .eqEffectLab) (d : CDerOn Sg E Ax R j) :
    Valid (EffSem.std he hi hw hl) j :=
  (valid_iff _ j).mpr (CDerOn.valid_std he hi hw hw' hl hs hr ht d)

section Closed

variable [Nonempty T.Fml] (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W)
  {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] (.arr A) .reg}
  {Pre : Set W}
  (init : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : Owned T) ∈ P.sat PUnit.unit)
include he hw init

/-- From a closed institutional typing to an institutional contract on
the actual scheduler, after erasing only the thread-node annotations. -/
theorem run_partial (hr : Region .part (.arr A Q φ) r P) :
    Native.Runs I.Mt.withSched .part (run (St.init (Tree.forget (r.den PUnit.unit))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  (Native.runs_iff ..).mpr ((region_part.mp hr).run_triple he hw init)

/-- The main thread must discharge its obligations to use total soundness. -/
theorem run_total (hr : Region .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) :
    Native.Runs I.Mt.withSched .tot (run (St.init (Tree.forget (r.den PUnit.unit))))
      Pre (Machine.plus (exitPostT Q)) :=
  (Native.runs_iff ..).mpr ((region_tot.mp hr).run_tripleTotal he hw init)

end Closed

/-- The scheduler is equivariant, so the finite support of its initial
state suffices. In particular a total contract with inhabited entry and
compatible frame is nonvacuous. -/
theorem scheduled_exit (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {r : CTm T [] (.arr A) .reg} {P : Set W} {Q : Set (I.ty A × W)}
    (hr : Native.Runs I.Mt.withSched .tot (run (St.init (Tree.forget (r.den PUnit.unit)))) P Q)
    {h g w : W} (hh : h ∈ P) (hj : Join h g w) :
    ∃ B x w', I.Mt.withSched.Exits (run (St.init (Tree.forget (r.den PUnit.unit)))) w B x w' := by
  let σ := St.init (Tree.forget (r.den PUnit.unit))
  refine Native.Runs.exists_exit _ (s := Nom.supp σ) (Machine.withSched_noInvent (I.mt_noInvent hi hw)) ?_ hr hh hj
  exact fun π hp => (smul_run π σ).trans (congrArg run (Nom.smul_eq_of_fixes_supp hp))

end Silmaril.SSA.SeparationInstitution.Concurrent
