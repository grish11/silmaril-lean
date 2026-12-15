module

public import Silmaril.Prelude.Niche.Types
public import Silmaril.Prelude.Layout.Defs

/-! # A restriction inherits the selected geometry, including default overrides. -/

@[expose] public section
namespace Silmaril.Restricted

universe u v
variable {T : Type u} {p : T → Prop}

instance [HasLayout T] : HasLayout (Restricted T p) := ⟨layoutOf T⟩

instance {A : Type v} (abi : A) [HasLayoutIn abi T] : HasLayoutIn abi (Restricted T p) :=
  ⟨layoutIn abi T⟩

end Silmaril.Restricted
