module

public import Silmaril.Prelude.OffsetSet.Named.Thms
public import Silmaril.Prelude.OffsetSet.Operations.Thms

/-! Row operations for arbitrary labels. Only spans are ever compared. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

open Named (Row)

variable {L : Type*}

def shiftRow (d : Nat) (r : Row L) : Row L := (r.1, shiftSpan d r.2)

def paddingRow (s : Span) : Row (Option L) := (none, s)

private theorem listRows_append (xs ys : List (Row L)) :
    Named.listRows (xs ++ ys) = Named.listRows xs ∪ Named.listRows ys :=
  Set.ext fun _ => List.mem_append

/-- Append anonymous fields while lifting original labels under `some`. -/
def withPadding (x : Named.Finite L) (gs : List Span) : Named.Finite (Option L) :=
  Quot.map (fun xs => xs ++ gs.map paddingRow)
    (fun _ _ e => by rw [listRows_append, listRows_append, e]) (x.relabel some)

theorem members_withPadding (x : Named.Finite L) (gs : List Span) :
    (withPadding x gs).members = Named.relabel some x.members ∪ paddingRow '' offsets gs := by
  induction x using Quot.inductionOn with | _ xs => ?_
  exact (listRows_append _ _).trans (congrArg₂ (· ∪ ·)
    (Named.listRows_map (Named.rowMap some) xs) (Set.ext fun _ => List.mem_map))

end Silmaril.OffsetSet.Operations
