module

import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Book
import Silmaril.Logic.ACL2.Recursive.Admitted.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.After
import Silmaril.Logic.ACL2.Recursive.Transport.Thms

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

-- The block moved after a preceding book.
#print axioms Recursive.Body.toTerm_mapOld
#print axioms Recursive.Block.equation_mapOld
#print axioms Recursive.Body.callsSatisfy_mapOld
#print axioms Recursive.Body.evalWith_mapOld
#print axioms Recursive.Block.terminatesBy_mapOld
#print axioms Recursive.Block.interpretBy_mapOld
#print axioms Recursive.Block.modelBy_mapOld_reduct
#print axioms membersFresh
#print axioms after_checked
#print axioms after_body
#print axioms after_equations
#print axioms pair_equation_mem
#print axioms after_models
#print axioms after_model

-- Collisions are side conditions, not chosen away. A preceding definition named SIL-EVENS breaks
-- member freshness; a preceding theorem named SIL-ODDS breaks theorem-name freshness.
def collidingWorld : World := World.initial.define (name := evensName) ⟨rfl, rfl⟩ pairBody

example : ¬ block.MembersFreshIn collidingWorld.signature := fun fresh => by
  have collision := fresh (k := 1) evensSelf.property
  contradiction

-- The colliding world names no theorems, so only the function-name requirement fails there.
example (name : Name) : collidingWorld.theoremAt name = none := rfl

def theoremWorld : World := prefixWorld.addTheorem oddsName ⟨rfl, rfl⟩ ⟨0, .truth⟩ .truth

example : ¬ blockAfter.TheoremNamesFresh theoremWorld := fun fresh => by
  have collision := fresh (k := 1) oddsSelf.property
  contradiction

-- The theorem world keeps `prefixWorld`'s signature, where the members are fresh, so only the
-- theorem-name requirement fails there.
example : block.MembersFreshIn theoremWorld.signature := membersFresh

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
