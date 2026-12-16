module

import Silmaril.SSA.RuleCorrespondence.Thms
meta import Lean

/-!
# Public clients for the rules of Neel Krishnaswami's λ_lab

See `NOTICES/KrishnaswamiSSA`. The examples use the standard nominal
heap, a real region typing, and distinct thread and lock parameters.
The last check inspects the rule families generated at elaboration time.
-/

open SSA SSA.Ref SSA.RuleCorrespondence
open scoped ProdAlg

section

variable (A : Type) [DecidableEq A] [Infinite A]

-- Allocate 7, free the fresh address, then return. Recover the equation
-- from the ghost laws and interpret it, including every external frame.
example :
    let r : RTm (Std.model A) [] (.arr .unit) .reg := .app .stoup .unit
    EqReg (.arr .unit .emp Fx.one)
      (.op Std.SEOp.alloc (Std.numT 7) (.op Std.SEOp.free (.var .z) r.wk.wk)) r .emp :=
  base_sound (alloc_free_via_new (BaseStructure.heapSubst A) (Std.numT 7)
    (a := Fx.one) (.app .stoup .unit (Fx.one_le _)) (.app .stoup .unit (Fx.one_le _)))

-- An equality of assertions does not license substitution in handles.
example (a b : A) :
    let Γ : Ctx Std.sig := [.base .tid, .base .lck]
    let U := Std.BodyIn.emp (𝔸 := A) (Γ := Γ)
    (U.fml 0).assn = ((U.star U).fml 0).assn ∧
      ¬ (handle (.var .z) (U.fml 0)).Entails (handle (.var .z) ((U.star U).fml 0)) := by
  have h := equivalent_bodies (𝔸 := A) (Δ := [.base .tid, .base .lck]) 0 ((.unit, b), a)
    (.var .z) (.var (.s .z))
  exact ⟨h.2.1, h.2.2.1⟩

end

-- Check every emitted constructor, including equation rules. Each On
-- constructor must take exactly its own admission premise after the
-- parameters. Each Step constructor must return the corresponding index.
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (source, tag, restricted, step, count) in
      [(``Der, ``BaseStructure.Rule, ``BaseStructure.On, ``BaseStructure.Step, 123),
       (``CDer, ``CRule, ``CDerOn, ``CStep, 116)] do
    let src ← getConstInfoInduct source
    unless src.ctors.length == count do throwError "unexpected rule count for {source}"
    for family in [tag, restricted, step] do
      let dst ← getConstInfoInduct family
      unless dst.ctors.map Name.getString! == src.ctors.map Name.getString! do
        throwError "constructor names differ in {family}"
    for ctor in src.ctors do
      let name := Name.mkSimple ctor.getString!
      let c := mkConst (tag ++ name)
      let decl ← getConstInfoCtor (restricted ++ name)
      forallBoundedTelescope decl.type (some (src.numParams + 2)) fun args _ => do
        let actual ← inferType args[src.numParams + 1]!
        unless actual == mkApp args[src.numParams]! c do throwError "incorrect restriction for {ctor}"
      let decl ← getConstInfoCtor (step ++ name)
      forallTelescope decl.type fun _ result => do
        unless result.getAppArgs[src.numParams + 1]! == c do throwError "incorrect index for {ctor}"
