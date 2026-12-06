module

public import Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering.Resolve

/-- A supplied capability resolves to a callable constant with no capture
input, only after the normal lexical resolver left the name unbound. -/
theorem resolveRead_supplied (context : Context) (name : String) (id : Lists.HostBuiltin)
    (legal : name.toList.head? ≠ some '$')
    (unbound : Starlark.resolveName context.locals context.globals name = .error (.undefinedName name))
    (installed : Lists.HostBuiltin.resolve context.profile.host name = some id) :
    resolveReadValue context name = .ok (.atom (.builtin (.host id)), none) := by
  simp [resolveReadValue, legal, unbound, installed]

/-- A lexical binding wins even if the caller installed a same-named capability. -/
theorem resolveRead_shadow (context : Context) (name : String) (slot : Binding)
    (legal : name.toList.head? ≠ some '$')
    (bound : Starlark.resolveName context.locals context.globals name = .ok (.bound slot)) :
    resolveReadValue context name = .ok (.atom (.read (.bound slot)), some slot) := by
  simp [resolveReadValue, legal, bound]

/-- A successful capability lookup recovers an entry in the caller's finite supply. -/
theorem hostLookup_mem {profile : Profile} {name : String} {id : Lists.HostBuiltin}
    (found : Lists.HostBuiltin.resolve profile.host name = some id) : id ∈ profile.host :=
  List.mem_of_find?_eq_some found

end Silmaril.Languages.Starlark.Functions.Lowering.Resolve
