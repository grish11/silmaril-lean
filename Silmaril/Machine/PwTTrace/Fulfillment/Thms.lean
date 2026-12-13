module

public import Silmaril.Machine.PwTTrace.Thms
public import Silmaril.Semantics.PwT.Fulfillment.Thms
import Silmaril.Proofs.Machine.PwTTrace.Fulfillment.LastWrite

public section

namespace Silmaril.Machine.PwTTrace

open Semantics.PwT

/-- In every witness of `Schedule P word`, each read takes its value from
the last preceding write to its location. The source name survives equal
labels. This concerns the full word before projection by `emit`. -/
theorem last_write {P : Model} {rf : Fulfillment.RF} (h : Fulfillment.Complete P rf)
    {word : List Action} (f : Fin word.length ≃ Occurrence P.events)
    (labels : ∀ i, P.label (f i).val = word.get i)
    (order : ∀ i j, P.dep (f i).val (f j).val → i < j)
    (j : Fin word.length) (read : (word.get j).isRead = true) :
    ∃ i, rf (f i).val (f j).val ∧ i < j ∧ (word.get i).matchesRead (word.get j) = true ∧
      ∀ k, k < j → (word.get k).blocks (word.get j) = true → k ≤ i :=
  Proofs.Machine.PwTTrace.last_write h f labels order j read

end Silmaril.Machine.PwTTrace
