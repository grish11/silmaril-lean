module

import Silmaril.Semantics.While.Brookes.Thms

/-!
# A guard sampled before a peer updates a byte

The selected arm requires a byte of one. In isolation it blocks after
reading zero. A fork can supply the missing transition even when nested
inside a loop.
-/

namespace Silmaril.Semantics.While.Brookes

open Silmaril.Semantics.Brookes (Behavior Command)
open Silmaril.Semantics.Brookes.While
open Syntax (Cmd PCmd)

private def move (edge : UInt8 × UInt8) : Command UInt8 :=
  effect fun s t => s = edge.1 ∧ t = edge.2

private def zero (_ : Unit) : Behavior UInt8 Bool :=
  test fun x => x == 0

private def guarded : Cmd (UInt8 × UInt8) Unit :=
  .ite () (.atom (1, 2)) .skip

private def fork : PCmd (UInt8 × UInt8) Unit :=
  .par guarded.toPar (.atom (0, 1))

private theorem open_gap : (denote move zero guarded).accepts [(0, 0), (1, 2)] () :=
  Behavior.bind_accepts_iff.mpr ⟨[(0, 0)], [(1, 2)], true,
    test_completes_iff.mpr ⟨rfl, rfl⟩, effect_completes_iff.mpr ⟨rfl, rfl⟩, .refl _⟩

private theorem isolated (t : UInt8) : ¬(denote move zero guarded).completes 0 t () := by
  simp [guarded, zero, move, branch_completes_iff, test_completes_iff, effect_completes_iff]

private theorem peer_fills_gap : (denotePar move zero fork).completes 0 2 () := by
  rw [fork, denotePar_par_completes_iff, denotePar_toPar, denotePar_atom]
  exact ⟨_, [(0, 1)], [(0, 0), (0, 1), (1, 2)], open_gap, effect_completes_iff.mpr ⟨rfl, rfl⟩,
    .left _ (.right _ (.left _ .nil)), .cons (.cons (.cons (.nil _)))⟩

private theorem fork_in_loop : (denotePar move zero (.whileDo () fork)).completes 0 2 () := by
  rw [denotePar_whileDo, loop_completes_iff]
  exact ⟨2, .single ⟨0, test_completes_iff.mpr ⟨rfl, rfl⟩, peer_fills_gap⟩,
    test_completes_iff.mpr ⟨rfl, rfl⟩⟩

end Silmaril.Semantics.While.Brookes
