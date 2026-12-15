module

public import Silmaril.Cerberus.Bmc.PwTCell.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Defs

/-! # The full three-vertex carrier of the single-cell comparison -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PwTCell

open Semantics.PwT

/-- Represent the initial NA store by a plain write on the reserved initial thread. -/
def initialStore (i : Byte) : Action := ⟨.store .plain .plain cell i.val, initThread⟩

/-- Vertex order on the three supported action IDs: 2, 0, 1. -/
def rank (e : Event) : Nat := if e = 2 then 0 else e + 1

/-- Extend the fixed result for comparison. Keep its logical fields verbatim.
No statement denotation is claimed for this enlarged carrier. -/
noncomputable def withInitial (i v r : Byte) : Model :=
  let P := result v r
  Model.ofNamed (Preexec.ids pre) (fun e => if e = 2 then initialStore i else P.label e)
    (fun d e => rank d < rank e) (fun _ => Nat.lt_irrefl _) Nat.lt_trans
    P.pre P.transform P.termination

/-- Proposed RF edge, including invalid choices. Only vertex 2 is a read.
Translate both vertices to action IDs before comparing with the named model. -/
def selected (k : Fin 3) : Fulfillment.RF :=
  fun d e => d = PreexecCat.actionId pre k ∧ e = PreexecCat.actionId pre (2 : Fin 3)

end Silmaril.Cerberus.Bmc.PwTCell
