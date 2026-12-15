module

import Silmaril.Prelude.Pun.Tests

/-! # Audit the main representation, padding and transfer results -/

open Silmaril.Pun
#print axioms conservative_iff
#print axioms Compatible.replace
#print axioms Compatible.zeroizing
#print axioms Zeroizing.pun
#print axioms Injection.unique_target
#print axioms Bijection.unique_source
#print axioms ofMasked_iff
#print axioms zeroizing_ofMasked_iff
#print axioms partialInjection_ofBytes
#print axioms capture
#print axioms WithZeros.essential
#print axioms zeroizing_iff
#print axioms zeroized_target_iff
#print axioms write_zeroized
#print axioms at_iff
#print axioms of_copy
#print axioms Tests.nontransitive
#print axioms Tests.strict
#print axioms Tests.regression_passes
