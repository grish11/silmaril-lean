module

public import Silmaril.Semantics.While.Expressions.Defs
public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs

/-!
# WHILE and the unfenced SPARC TSO language

The syntax of Kavanagh and Brookes (§3.1) stores the same binary functions
as shared WHILE expressions. Translation preserves them without evaluation.
There are no extension atoms or fences in this correspondence.
-/

@[expose] public section

namespace Silmaril.Semantics.While.SparcTso

universe u v
variable {ι : Type u} {V : Type v}

def toVExp : VExpr ι V → Semantics.SparcTso.VExp ι V
  | .val v => .val v
  | .var x => .var x
  | .bin f l r => .bin f (toVExp l) (toVExp r)

def fromVExp : Semantics.SparcTso.VExp ι V → VExpr ι V
  | .val v => .val v
  | .var x => .var x
  | .bin f l r => .bin f (fromVExp l) (fromVExp r)

def toBExp : BExpr ι V → Semantics.SparcTso.BExp ι V
  | .lit b => .lit b
  | .rel f l r => .rel f (toVExp l) (toVExp r)
  | .not b => .not (toBExp b)
  | .conn f l r => .conn f (toBExp l) (toBExp r)

def fromBExp : Semantics.SparcTso.BExp ι V → BExpr ι V
  | .lit b => .lit b
  | .rel f l r => .rel f (fromVExp l) (fromVExp r)
  | .not b => .not (fromBExp b)
  | .conn f l r => .conn f (fromBExp l) (fromBExp r)

def toAtom : Atom ι V Empty → Semantics.SparcTso.Cmd ι V
  | .assign x e => .assign x (toVExp e)
  | .extra x => nomatch x

/-- Preserve every constructor, including nested forks, without unrolling loops. -/
def toCmd : PProgram ι V Empty → Semantics.SparcTso.Cmd ι V
  | .skip => .skip
  | .atom a => toAtom a
  | .seq p q => .seq (toCmd p) (toCmd q)
  | .ite g p q => .ite (toBExp g) (toCmd p) (toCmd q)
  | .whileDo g p => .whileDo (toBExp g) (toCmd p)
  | .par p q => .par (toCmd p) (toCmd q)

def fromCmd : Semantics.SparcTso.Cmd ι V → PProgram ι V Empty
  | .skip => .skip
  | .assign x e => .atom (.assign x (fromVExp e))
  | .seq p q => .seq (fromCmd p) (fromCmd q)
  | .ite g p q => .ite (fromBExp g) (fromCmd p) (fromCmd q)
  | .whileDo g p => .whileDo (fromBExp g) (fromCmd p)
  | .par p q => .par (fromCmd p) (fromCmd q)

/-- The sequential translation factors through inclusion of fork-free trees. -/
def seqToCmd (p : Program ι V Empty) : Semantics.SparcTso.Cmd ι V :=
  toCmd p.toPar

end Silmaril.Semantics.While.SparcTso
