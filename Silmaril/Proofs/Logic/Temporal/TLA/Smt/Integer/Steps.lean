module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps

open Silmaril.Logic.Temporal.TLA Smt.Integer Smt.Integer.Steps Smt.Integer.Leaf
open DataElab.Tagged

universe u

theorem valid_of_leaves {policy : Policy.{u}} :
    ∀ (tree : Tree) (s : Statement), (∀ leaf ∈ tree.leaves s, leaf.Valid policy) →
      s.obligation.Valid policy
  | .leaf citations, s, valid => ByOnly.valid_statement (valid _ (List.mem_singleton_self _))
  | .step level label formula proof rest, s, valid => by
    have established := valid_of_leaves proof (asserting s formula)
      fun leaf member => valid leaf (List.mem_append_left _ member)
    have closed := valid_of_leaves rest (after s level label formula)
      fun leaf member => valid leaf (List.mem_append_right _ member)
    intro v context
    apply closed v
    intro h member
    simp only [after, Statement.obligation, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact context h member
    · exact established v context

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps
