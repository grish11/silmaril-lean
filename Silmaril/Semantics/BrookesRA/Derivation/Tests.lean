module

public import Silmaril.Semantics.BrookesRA.Derivation.Thms
public import Silmaril.Semantics.BrookesRA.Polling.Thms

public section

namespace Silmaril.Semantics.BrookesRA.Derivation

attribute [local instance] Publication.byte_countable

/-- The shared-source example also has a finite derivation without a
guard bound, ending with the CAS update in the joined view. -/
theorem polling_derives {M : Model} (m : M.hasConcrete) :
    Derives (fun a _ => While.atom (Polling.extra M) a) (fun g _ => While.guard g)
      (fun _ _ _ => ()) Polling.test ()
      (segment Publication.zero Publication.start Polling.two Polling.finalMem) () :=
  derives_of_accepts (Polling.test_hits m)

end Silmaril.Semantics.BrookesRA.Derivation
