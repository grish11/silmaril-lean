module

import Silmaril.Machine.C.Api.SysV.Defs

/-! Qualified constructors and projections remain available through the older API. -/

namespace Silmaril

example (f : C.Api.SysV.FieldLayout) :
    C.Api.SysV.FieldLayout.mk (C.Api.SysV.FieldLayout.name f) (C.Api.SysV.FieldLayout.offset f)
      (C.Api.SysV.FieldLayout.width f) (C.Api.SysV.FieldLayout.alignment f) = f := rfl

example (l : C.Api.SysV.AggregateLayout) :
    C.Api.SysV.AggregateLayout.mk (C.Api.SysV.AggregateLayout.name l)
      (C.Api.SysV.AggregateLayout.size l) (C.Api.SysV.AggregateLayout.alignment l)
      (C.Api.SysV.AggregateLayout.fields l) = l := rfl

example (l : C.Api.SysV.AggregateLayout) :
    C.Api.SysV.AggregateLayout.WellFormed l ↔ X86.SystemV.AggregateLayout.WellFormed l := Iff.rfl

end Silmaril
