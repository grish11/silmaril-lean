module

public import Silmaril.Logic.WhileInstitution.Support.Defs

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Support

open Silmaril.Logic.WhileInstitution.Support
open Silmaril.Semantics.While

universe u u' v w w'
variable {ι : Type u} {κ : Type u'} {V : Type v} {X : Type w} {Y : Type w'}
variable (f : ι → κ) (h : X → Y) (extra : X → Occurrences ι) (extra' : Y → Occurrences κ)

theorem valueReads_map (e : VExpr ι V) : valueReads (e.map f) = (valueReads e).map f := by
  induction e <;> simp [VExpr.map, valueReads, *]

theorem guardReads_map (b : BExpr ι V) : guardReads (b.map f) = (guardReads b).map f := by
  induction b <;> simp [BExpr.map, guardReads, valueReads_map, *]

theorem atomAccesses_map (he : ∀ a, extra' (h a) = rename f (extra a)) (a : Atom ι V X) :
    atomAccesses extra' (a.map f h) = rename f (atomAccesses extra a) := by
  cases a with
  | extra a => exact he a
  | assign x e => funext k; cases k <;> simp [Atom.map, atomAccesses, rename, valueReads_map]

private theorem map_join (l r : Summary ι) :
    (l.join r).map f = (l.map f).join (r.map f) := by
  simp [Summary.map, Summary.join, rename]
  exact funext fun _ => List.map_append

private theorem map_guarded (g : BExpr ι V) (s : Summary ι) :
    (s.guarded g).map f = (s.map f).guarded (g.map f) := by
  rw [Summary.guarded, map_join, Summary.guarded]
  congr 1
  simp only [Summary.map, Summary.leaf, List.map_nil, Summary.mk.injEq, and_true]
  funext k
  cases k <;> simp [rename, guardReads_map]

private theorem map_fork (l r : Summary ι) :
    (l.fork r).map f = (l.map f).fork (r.map f) := by
  simp [Summary.map, Summary.fork, Summary.join, rename]
  exact funext fun _ => List.map_append

theorem summarizePar_map (he : ∀ a, extra' (h a) = rename f (extra a)) (p : PProgram ι V X) :
    summarizePar extra' (p.map (Atom.map f h) (BExpr.map f)) =
      (summarizePar extra p).map f := by
  unfold summarizePar
  induction p <;>
    simp only [Syntax.PCmd.map, Syntax.PCmd.fold, Function.comp_apply,
      atomAccesses_map f h extra extra' he, Summary.branch, map_join, map_guarded, map_fork, *]
  all_goals rfl

end Silmaril.Proofs.Logic.WhileInstitution.Support
