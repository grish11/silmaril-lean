module

public import Silmaril.Logic.WhileInstitution.Programs.Defs
public import Silmaril.Semantics.While.Brookes.Defs

/-!
# Finite Brookes completions as WHILE observations

Brookes, [Full Abstraction for a Shared-Variable Parallel Language](https://doi.org/10.1006/inco.1996.0056),
§6, uses terminating transition traces closed under stuttering and mumbling.
Here we keep just the initial and final stores of a contiguous completion.
Apply this projection **after** interpreting the whole tree. Gaps in a
child's trace can be filled by a peer. No contextual completeness or
divergence observation is claimed.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Brookes

open Silmaril.Semantics.Brookes (Behavior Command)
open Silmaril.Semantics.While.Brookes (denote denotePar)
open Silmaril.Semantics.While.Syntax (Cmd PCmd)

variable {X Y Store : Type*}

/-- Singleton acceptance in the closed behavior. -/
def endpoints (c : Command Store) : Set (Store × Store) :=
  {st | c.completes st.1 st.2 ()}

variable (atom : X → Command Store) (guard : Y → Behavior Store Bool)

def seqModel : Cmd X Y → Set (Store × Store) :=
  endpoints ∘ denote atom guard

def parModel : PCmd X Y → Set (Store × Store) :=
  endpoints ∘ denotePar atom guard

end Silmaril.Logic.WhileInstitution.Brookes
