module

public import Silmaril.Semantics.SparcTso.Fence.Defs
public import Silmaril.Semantics.While.Quotation.Defs

/-! # SPARC targets for WHILE quotation

The four original scoped entry points keep their target ascriptions and
resolve bare identifiers as Lean locations. The shared `while%` entry point
uses literal spellings and accepts Lean locations through `loc(t)`.
-/

namespace Silmaril.Semantics.SparcTso

@[expose] public section

open Silmaril.Semantics.While.Quote

universe u v
variable {ι : Type u} {V : Type v}

instance : Value (VExp ι V) ι V := ⟨.val, .var, .bin⟩
instance : Guard (BExp ι V) (VExp ι V) V := ⟨.lit, .not, .rel, .conn⟩
instance : Assignment (ι × VExp ι V) ι (VExp ι V) := ⟨Prod.mk⟩

instance : ParallelWhile (Cmd ι V) (ι × VExp ι V) (BExp ι V) where
  toWhile := ⟨.skip, fun a => .assign a.1 a.2, .seq, .ite, .whileDo⟩
  par := .par

instance : ParallelWhile (FCmd ι V) (ι × VExp ι V) (BExp ι V) where
  toWhile := ⟨.skip, fun a => .assign a.1 a.2, .seq, .ite, .whileDo⟩
  par := .par

instance : Fence (FCmd ι V) := ⟨.fence⟩

end

public meta section

open Silmaril.Semantics.While.Quote

-- Keep legacy quotations usable in constructor patterns and independent of
-- any local syntax-builder instances.
private def legacy : Heads where
  location x := `($x:ident)
  val := `(VExp.val)
  var := `(VExp.var)
  bin := `(VExp.bin)
  lit := `(BExp.lit)
  neg := `(BExp.not)
  rel := `(BExp.rel)
  conn := `(BExp.conn)
  skip := `(.skip)
  fence := `(FCmd.fence)
  assign x e := `(.assign $x $e)
  seq := `(.seq)
  par := `(.par)
  ite := `(.ite)
  whileDo := `(.whileDo)

scoped macro "sparcv%[" e:sparcExpr "]" : term => do
  `(($(← expandExpr legacy e) : VExp _ _))

scoped macro "sparcb%[" b:sparcExpr "]" : term => do
  `(($(← expandExpr legacy b) : BExp _ _))

scoped macro "sparc%[" c:sparcCmd "]" : term => do
  `(($(← expandCmd legacy c) : Cmd _ _))

scoped macro "sparcf%[" c:sparcCmd "]" : term => do
  `(($(← expandCmd legacy c) : FCmd _ _))

end

end Silmaril.Semantics.SparcTso
