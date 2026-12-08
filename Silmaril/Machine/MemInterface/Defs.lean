module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Generic dependent interface category

A **dependent interface** `Interface` packages a type of commands and a reply
type for each command.  The command/reply decomposition is structurally analogous
to the `outcome` / continuation style of Sail's concurrency interface
(rems-project/sail e9e7eb3..., lib/concurrency_interface/read_write_v2.sail),
where each operation returns a typed result to the caller.

A morphism `A ⟶ B` sends commands forward (`cmdMap : A.Cmd → B.Cmd`) and
adapts replies contravariantly (`replyMap : ∀ c, B.Reply (cmdMap c) → A.Reply c`).
This categorical structure — identity, composition, and the functor laws — is our
own construction; it is not part of the Sail source.  Intuitively a morphism
"simulates" A through B: each A-command is enacted as a B-command and the
B-reply is converted back to what A expects.  This is the standard arena / lens
structure at the simple (non-dependent) level.

This file defines:
- `Interface`: dependent interface (Cmd, Reply)
- `Interface.Hom`: morphisms (forward cmdMap, contravariant replyMap)
- `Interface.instCategory`: the Category instance
- `Interface.Hom.ext_of_eq`: the extensionality lemma for morphisms
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface

open CategoryTheory

/-- A **Sail-style dependent interface**: a type of commands and, for each
command, the type of replies the caller receives back from the system. -/
structure Interface : Type 1 where
  /-- The type of commands that can be issued. -/
  Cmd   : Type
  /-- The reply type for each command. -/
  Reply : Cmd → Type

namespace Interface

/-- A morphism of interfaces `A ⟶ B` consists of a forward command map and a
contravariant reply adapter: every A-command is enacted as a B-command, and the
B-reply is converted back to what A expects.

This is our categorical construction: `cmdMap` picks the B-command for each
A-command, and `replyMap` translates the B-result back to the A-caller. -/
structure Hom (A B : Interface) : Type where
  /-- Forward map on commands: each A-command maps to a B-command. -/
  cmdMap   : A.Cmd → B.Cmd
  /-- Contravariant adapter on replies: a B-reply for `cmdMap c` gives an
  A-reply for `c`. -/
  replyMap : ∀ (c : A.Cmd), B.Reply (cmdMap c) → A.Reply c

/-- The category of dependent interfaces.

Identity: the identity morphism maps each command to itself and each reply to
itself.  Composition: `f ≫ g` applies `f` then `g` on commands, and applies the
reply adapters in reverse order.  All laws hold by definitional reduction. -/
instance instCategory : Category Interface where
  Hom   := Hom
  id  _ := ⟨id, fun _ r => r⟩
  comp f g := ⟨g.cmdMap ∘ f.cmdMap, fun c r => f.replyMap c (g.replyMap (f.cmdMap c) r)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for interface morphisms: two morphisms with equal command
maps and equal reply adapters (up to the transport along the command-map
equality) are equal. -/
theorem Hom.ext_of_eq {A B : Interface} {f g : A ⟶ B}
    (hcmd : f.cmdMap = g.cmdMap)
    (hrep  : ∀ c r, f.replyMap c r = g.replyMap c (hcmd ▸ r)) : f = g := by
  obtain ⟨fcmd, frep⟩ := f
  obtain ⟨gcmd, grep⟩ := g
  subst hcmd
  congr 1
  funext c r
  exact hrep c r

end Interface

end Silmaril.Machine.MemInterface
