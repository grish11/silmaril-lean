module

public import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Defs

public section

namespace Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Proofs

universe u v i
variable {α : Type u} {β : Type v}

theorem eval_cnf (p : α → Prop) (t : Tree.{u,i} α) :
    evalCNF p (cnf t) ↔ Tree.eval p t := by
  induction t with
  | atom a => exact ⟨fun h => (h PUnit.unit).elim (fun _ ha => ha), fun h _ => ⟨PUnit.unit, h⟩⟩
  | all I ts ih =>
    exact (Family.all_flatten ⟨I, fun k => cnf (ts k)⟩ (Family.any p)).trans
      (forall_congr' ih)
  | any I ts ih =>
    exact (evalCNF_product p ⟨I, fun k => cnf (ts k)⟩).trans (exists_congr ih)

theorem eval_dnf (p : α → Prop) (t : Tree.{u,i} α) :
    evalDNF p (dnf t) ↔ Tree.eval p t := by
  induction t with
  | atom a => exact ⟨fun ⟨_, h⟩ => h PUnit.unit, fun h => ⟨PUnit.unit, fun _ => h⟩⟩
  | all I ts ih =>
    exact (evalDNF_product p ⟨I, fun k => dnf (ts k)⟩).trans (forall_congr' ih)
  | any I ts ih =>
    exact (Family.any_flatten ⟨I, fun k => dnf (ts k)⟩ (Family.all p)).trans
      (exists_congr ih)

theorem cnf_map (f : α → β) (t : Tree.{u,i} α) :
    cnf (Tree.map f t) = map f (cnf t) := by
  induction t with
  | atom => rfl
  | all I ts ih | any I ts ih =>
    simp only [Tree.map_all, Tree.map_any, cnf, ih]
    rfl

theorem dnf_map (f : α → β) (t : Tree.{u,i} α) :
    dnf (Tree.map f t) = map f (dnf t) := by
  induction t with
  | atom => rfl
  | all I ts ih | any I ts ih =>
    simp only [Tree.map_all, Tree.map_any, dnf, ih]
    rfl

end Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Proofs
