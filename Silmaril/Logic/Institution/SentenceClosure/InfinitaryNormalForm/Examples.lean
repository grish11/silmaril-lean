module

import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

/-! Regression cases for both polarities and the size of the choice product. -/

namespace Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

private def binaryRows : Form.{0,0} (Nat × Bool) :=
  ⟨Nat, fun n => ⟨Bool, fun b => (n, b)⟩⟩

private theorem full_product : (distribute binaryRows).Index = (Nat → Bool) := rfl

-- The product has no countable enumeration.
private theorem not_countably_enumerable (g : Nat → (distribute binaryRows).Index) :
    ¬ Function.Surjective g := by
  intro hg
  obtain ⟨b, h⟩ := Function.exists_fixed_point_of_surjective g hg Bool.not
  exact (Bool.not_eq_self b).mp h

private theorem infinite_cnf (p : Nat × Bool → Prop) :
    evalDNF p (dnf (realizeCNF binaryRows)) ↔ ∀ n, ∃ b, p (n, b) :=
  eval_dnf p _

private theorem infinite_dnf (p : Nat × Bool → Prop) :
    evalCNF p (cnf (realizeDNF binaryRows)) ↔ ∃ n, ∀ b, p (n, b) :=
  eval_cnf p _

-- Forgetting the Boolean gives duplicate atoms in every row. It cannot shrink the product.
private theorem duplicate_product :
    (distribute (map Prod.fst binaryRows)).Index = (Nat → Bool) := rfl

private theorem normalize_projection :
    dnf (Tree.map Prod.fst (realizeCNF binaryRows)) =
      map Prod.fst (dnf (realizeCNF binaryRows)) :=
  dnf_map _ _

private theorem realize_projection :
    realizeCNF (map Prod.fst binaryRows) = Tree.map Prod.fst (realizeCNF binaryRows) :=
  realizeCNF_map _ _

private def emptyRows : Form.{0,0} Empty :=
  ⟨Empty, Empty.elim⟩

private def oneEmptyRow : Form.{0,0} Empty :=
  ⟨Unit, fun _ => ⟨Empty, id⟩⟩

private theorem empty_cnf (p : Empty → Prop) : evalDNF p (distribute emptyRows) :=
  (evalDNF_distribute p emptyRows).mpr (fun k => nomatch k)

private theorem empty_dnf (p : Empty → Prop) : ¬ evalCNF p (distribute emptyRows) :=
  fun h => ((evalCNF_distribute p emptyRows).mp h).elim (fun k _ => nomatch k)

private theorem empty_clause (p : Empty → Prop) : ¬ evalDNF p (distribute oneEmptyRow) :=
  fun h => ((evalDNF_distribute p oneEmptyRow).mp h ()).elim (fun k _ => nomatch k)

private theorem empty_term (p : Empty → Prop) : evalCNF p (distribute oneEmptyRow) :=
  (evalCNF_distribute p oneEmptyRow).mpr ⟨(), fun k => nomatch k⟩

end Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm
