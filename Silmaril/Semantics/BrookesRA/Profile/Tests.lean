module

public import Silmaril.Semantics.BrookesRA.Profile.Thms
public import Silmaril.Semantics.BrookesRA.Derivation.Tests

public section

namespace Silmaril.Semantics.BrookesRA.Profile

attribute [local instance] Publication.byte_countable

theorem generating_not_neutral :
    bind (ret (L := Unit) (V := UInt8) (M := .generating) ()) ret ≠ ret () :=
  neutrality_fails Publication.initial (.inr rfl) ()

theorem cas_extension_abstract (a : Unit) :
    abstracts (Polling.extra .concrete a) (Polling.extra .abstract a) :=
  bind_abstract (rmw_abstract () _) (fun _ => ret_abstract ())

/-- Every post-join result transfers, even beyond the particular constructed run. -/
theorem polling_transfers {x : UInt8}
    (h : While.readsAfter (Polling.extra .concrete) Polling.test () Publication.zero
      Publication.start x) :
    While.readsAfter (Polling.extra .abstract) Polling.test () Publication.zero Publication.start x :=
  readsAfter_abstract cas_extension_abstract h

end Silmaril.Semantics.BrookesRA.Profile
