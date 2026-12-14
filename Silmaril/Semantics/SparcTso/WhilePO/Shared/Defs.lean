module

public import Silmaril.Semantics.Pomset.While.Shared.Defs
public import Silmaril.Semantics.SparcTso.WhilePO.Defs
public import Silmaril.Semantics.While.SparcTso.Syntax.Defs

/-! # Kavanagh–Brookes program order on shared WHILE syntax -/

@[expose] public section

namespace Silmaril.Semantics.SparcTso.WhilePO.Shared

open Silmaril.Semantics.While (PProgram)
open Silmaril.Semantics.While.SparcTso (toAtom toBExp)

universe u v

/-- Translate only the leaves and guards. Control is interpreted by the
shared fold. The unfenced source language has no extension leaves. -/
def program {X : Type u} {V : Type v} (p : PProgram X V Empty) :
    Pomset.While.Language.{0} (Act X V) :=
  Pomset.While.Shared.parallel Cmd.skip.ppo (WhilePO.program ∘ toAtom) (BExp.ppoAt ∘ toBExp) p

end Silmaril.Semantics.SparcTso.WhilePO.Shared
