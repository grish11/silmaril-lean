module

public import Silmaril.Semantics.While.SparcTso.Syntax.Defs
public import Silmaril.Semantics.While.Syntax.Thms
public import Silmaril.Semantics.SparcTso.Evaluation.Defs

/-! # Round trips and location renaming for unfenced SPARC syntax -/

public section

namespace Silmaril.Semantics.While.SparcTso

universe u v w
variable {ι : Type u} {κ : Type v} {V : Type w}

@[simp] theorem from_toVExp (e : VExpr ι V) : fromVExp (toVExp e) = e := by
  induction e <;> simp [fromVExp, toVExp, *]

@[simp] theorem to_fromVExp (e : Semantics.SparcTso.VExp ι V) : toVExp (fromVExp e) = e := by
  induction e <;> simp [fromVExp, toVExp, *]

@[simp] theorem from_toBExp (g : BExpr ι V) : fromBExp (toBExp g) = g := by
  induction g <;> simp [fromBExp, toBExp, *]

@[simp] theorem to_fromBExp (g : Semantics.SparcTso.BExp ι V) : toBExp (fromBExp g) = g := by
  induction g <;> simp [fromBExp, toBExp, *]

@[simp] theorem from_toAtom (a : Atom ι V Empty) : fromCmd (toAtom a) = .atom a := by
  cases a with
  | assign x e => simp [toAtom, fromCmd]
  | extra x => exact x.elim

@[simp] theorem from_toCmd (p : PProgram ι V Empty) : fromCmd (toCmd p) = p := by
  induction p <;> simp [toCmd, fromCmd, *]

@[simp] theorem to_fromCmd (p : Semantics.SparcTso.Cmd ι V) : toCmd (fromCmd p) = p := by
  induction p <;> simp [fromCmd, toCmd, toAtom, *]

/-- A bijection of syntax trees. It uses no decidability of operator equality. -/
@[expose] def cmdEquiv : PProgram ι V Empty ≃ Semantics.SparcTso.Cmd ι V :=
  ⟨toCmd, fromCmd, from_toCmd, to_fromCmd⟩

theorem toCmd_injective : Function.Injective (toCmd (ι := ι) (V := V)) :=
  cmdEquiv.injective

theorem seqToCmd_injective : Function.Injective (seqToCmd (ι := ι) (V := V)) :=
  toCmd_injective.comp Syntax.Cmd.toPar_injective

variable (f : ι → κ)

theorem toVExp_map (e : VExpr ι V) : toVExp (e.map f) = (toVExp e).rename f := by
  induction e <;> simp [VExpr.map, toVExp, Semantics.SparcTso.VExp.rename, *]

theorem toBExp_map (g : BExpr ι V) : toBExp (g.map f) = (toBExp g).rename f := by
  induction g <;> simp [BExpr.map, toBExp, Semantics.SparcTso.BExp.rename, toVExp_map, *]

theorem toAtom_map (a : Atom ι V Empty) : toAtom (a.map f id) = (toAtom a).rename f := by
  cases a with
  | assign x e => simp [Atom.map, toAtom, Semantics.SparcTso.Cmd.rename, toVExp_map]
  | extra x => exact x.elim

/-- Both assignment targets and guard reads follow the same location map. -/
theorem toCmd_map (p : PProgram ι V Empty) :
    toCmd (p.map (Atom.map f id) (BExpr.map f)) = (toCmd p).rename f := by
  induction p <;>
    simp [Syntax.PCmd.map, toCmd, Semantics.SparcTso.Cmd.rename, toAtom_map, toBExp_map, *]

theorem fromCmd_rename (c : Semantics.SparcTso.Cmd ι V) :
    fromCmd (c.rename f) = (fromCmd c).map (Atom.map f id) (BExpr.map f) := by
  apply toCmd_injective
  simp only [toCmd_map, to_fromCmd]

theorem seqToCmd_map (p : Program ι V Empty) :
    seqToCmd (p.map (Atom.map f id) (BExpr.map f)) = (seqToCmd p).rename f := by
  rw [seqToCmd, Syntax.Cmd.toPar_map, toCmd_map]
  rfl

end Silmaril.Semantics.While.SparcTso
