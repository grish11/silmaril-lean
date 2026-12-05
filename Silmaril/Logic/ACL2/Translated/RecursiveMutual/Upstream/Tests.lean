module

import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Book
import Silmaril.Logic.ACL2.Recursive.Admitted.Thms

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream

#print axioms accepted
#print axioms terminates
#print axioms guard_table
#print axioms callee_bodies
#print axioms memberLaw
#print axioms evens_equation
#print axioms odds_equation
#print axioms evens_verified
#print axioms odds_verified
#print axioms evens_guarded
#print axioms odds_guarded
#print axioms member_guard_iff
#print axioms mutual_step
#print axioms mutual_activations_wf
#print axioms mutual_activations
#print axioms evens_activates_odds
#print axioms stuck_arg_eq
#print axioms stuck_rejected

-- The admitted block as one world event, and a following book.
#print axioms Recursive.AdmittedBlock.terminates
#print axioms Recursive.AdmittedBlock.equation_mem
#print axioms Recursive.AdmittedBlock.models
#print axioms Recursive.AdmittedBlock.checked
#print axioms Recursive.AdmittedBlock.book_expand
#print axioms atomic
#print axioms equations_mem
#print axioms worldModel_interpret
#print axioms worldModel_reduct
#print axioms world_models
#print axioms world_guarded
#print axioms odds_term
#print axioms skipEvensProof
#print axioms skipEvens_from_equations
#print axioms development
#print axioms development_checked
#print axioms development_model
#print axioms stuck_not_admitted
#print axioms stuck_members_alone

-- `Block.extendWorld` is not gated by admission: the edited clique still extends the world as a
-- bare block. The gate is `AdmittedBlock`, which the edited clique cannot inhabit.
example : World := stuckBlock.extendWorld World.initial (fun _ => rfl)

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
