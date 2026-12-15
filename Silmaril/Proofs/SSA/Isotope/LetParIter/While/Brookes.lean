module

public import Silmaril.SSA.Isotope.LetParIter.While.Brookes.Defs

public section

namespace Silmaril.Isotope.LetParIter.While.Brookes.Proofs

open Silmaril.Semantics.Brookes (Behavior Command)
open Silmaril.Semantics.While.Brookes (denotePar)
open Silmaril.Semantics.While.Syntax (PCmd)

universe u v

variable {Store : Type}

private theorem select {X : Type} (g : Behavior Store Bool) (yes no : Behavior Store X) :
    (encodeGuard g).bind (Sum.elim (fun _ => no) (fun _ => yes)) =
      Silmaril.Semantics.Brookes.While.branch g yes no := by
  rw [encodeGuard, Behavior.bind_mapResult]
  apply congrArg g.bind
  funext b
  cases b <;> rfl

private theorem loop_eq (g : Behavior Store Bool) (x : Command Store) :
    loop (encodeGuard g) x = Silmaril.Semantics.Brookes.While.loop g x := by
  apply congrArg (fun f : Unit → Behavior Store Test => Behavior.iterate f ())
  funext _
  exact select g _ _

private theorem fork_eq (x y : Command Store) :
    fork (Behavior.parallelPairing Store).pair x y = Command.parallel x y := by
  change (Behavior.parallel x y).bind (Behavior.ret ∘ fun _ => ()) = _
  rw [← Behavior.mapResult_eq_bind]
  apply Behavior.ext
  intro trace result
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨((), ()), h, rfl⟩⟩

theorem evalPar_eq_denotePar {A : Type u} {G : Type v}
    (atom : A → Command Store) (guard : G → Behavior Store Bool) (c : PCmd A G) :
    evalPar atom (encodeGuard ∘ guard) (Behavior.parallelPairing Store).pair c =
      denotePar atom guard c := by
  induction c with
  | skip | atom => rfl
  | seq x y hx hy => exact congrArg₂ Command.seq hx hy
  | ite b x y hx hy =>
    exact (select (guard b) _ _).trans
      (congrArg₂ (Silmaril.Semantics.Brookes.While.branch (guard b)) hx hy)
  | whileDo b x hx =>
    exact (loop_eq (guard b) _).trans (congrArg (Silmaril.Semantics.Brookes.While.loop (guard b)) hx)
  | par x y hx hy => exact (fork_eq _ _).trans (congrArg₂ Command.parallel hx hy)

end Silmaril.Isotope.LetParIter.While.Brookes.Proofs
