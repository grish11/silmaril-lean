module

public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs
import Silmaril.Proofs.Semantics.SparcTso.ProgramOrder.Basic

/-!
# SPARC TSO: program-order denotations are program orders

Every pomset in `P_PO(c)` is a program order in the sense of Def. 2.2
(Kavanagh–Brookes, arXiv:1711.00931v4): its labels lie in `A_PO` and it has the
finite height property, including the infinite unrollings `I^ω` of loops.
Proofs are in `Silmaril.Proofs.Semantics.SparcTso.ProgramOrder.Basic`.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

theorem VExp.ppo_programOrder (e : VExp Loc Val) {p : TPomset Loc Val × Val}
    (h : p ∈ e.ppo) : ProgramOrder p.1 :=
  Proofs.Semantics.SparcTso.ProgramOrder.vexp_po e h

theorem BExp.ppo_programOrder (b : BExp Loc Val) {p : TPomset Loc Val × Bool}
    (h : p ∈ b.ppo) : ProgramOrder p.1 :=
  Proofs.Semantics.SparcTso.ProgramOrder.bexp_po b h

theorem Cmd.ppo_programOrder (c : Cmd Loc Val) {P : TPomset Loc Val} (h : P ∈ c.ppo) :
    ProgramOrder P :=
  Proofs.Semantics.SparcTso.ProgramOrder.cmd_po c P h

end Silmaril.Semantics.SparcTso
