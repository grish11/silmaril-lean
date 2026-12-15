module

import Silmaril.X86.SystemV.Layout.Thms
import Silmaril.X86.ABI.SysV.Layout.Defs
import Silmaril.Prelude.CLayout.Examples

/-! Compare byte geometry with the LP64 classification tree's bit offsets. -/

namespace Silmaril.X86.SystemV

open CLayout.Examples (envelope)
open Silmaril.X86.ABI.SysV (Ty)

private def charTy : Ty := .scalar (.integer .char .signed)

private def outer (packed : Bool) : Ty :=
  let inner := Ty.struct [charTy, .scalar (.integer .long .signed)]
  let payload := Ty.union [.array charTy 9, Ty.double]
  Ty.struct [charTy, payload, .array inner 2, charTy] { packed }

example (packed : Bool) :
    let l := aggregateLayout (envelope packed)
    (outer packed).layout.toOption.map (fun a => (a.object.size, a.object.align, a.offsets)) =
      some (l.size, l.alignment, l.rows.map (fun r => 8 * r.span.start)) := by
  cases packed <;> decide +kernel

example (names : Fin 4 → String) :
    (AggregateLayout.ofStruct (aggregateLayout (envelope true)) rfl "Packed" names).WellFormed :=
  AggregateLayout.ofStruct_wellFormed _ _ _ _ (by decide +kernel)

end Silmaril.X86.SystemV
