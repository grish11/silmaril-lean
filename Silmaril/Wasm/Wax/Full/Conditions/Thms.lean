module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Conditions

public section

/-! # Configurations: the regions decide every atom

The checked part of the configuration model (`Conditions.Defs`). Every value of a string
or version variable lies in one of the variable's regions, and that region compares with
each constant of the variable exactly as the value does. So each atom of a condition
(`x = "s"`, `x != "s"`, `v op (a, b, c)`) has one value per region, and enumerating the
regions misses no assignment of values. This holds for the integer triples `-D` can give
and for every other value.

What is not proved here, and rests on the definitions of upstream's theories and on the
differential tests, is the converse direction: upstream also explores every
combination of regions, including gaps with no integer inside (its `Leq` theory is
dense). -/

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- Every version value has a region comparing with every constant as it does. -/
theorem version_region_complete (cs : List (Int × Int × Int)) (v : Int × Int × Int) :
    ∃ r ∈ versionRegions cs, ∀ c ∈ cs, compareVersion v c = compareRegion r c :=
  Proofs.Wasm.Wax.Full.Conditions.version_region_complete cs v

/-- Every string value has a region equal to each constant exactly when it is. -/
theorem string_region_complete (cs : List (List UInt8)) (s : List UInt8) :
    ∃ r ∈ stringRegions cs, ∀ c ∈ cs, (r == some c) = (s == c) :=
  Proofs.Wasm.Wax.Full.Conditions.string_region_complete cs s

end Silmaril.Wasm.Wax.Full.Conditions
