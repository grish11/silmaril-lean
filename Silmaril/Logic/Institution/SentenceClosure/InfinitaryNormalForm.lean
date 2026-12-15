module

public import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Defs
import Silmaril.Proofs.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Laws

/-!
# Infinitary positive CNF and DNF

Every well-founded indexed positive tree has both normal forms. The conversions
preserve and reflect satisfaction for every valuation and commute with atom
renaming as equalities of syntax, even when atom names merge. Normalization and
realization give semantic round trips. They need not restore the original indices.

For atoms in `Type u` and branching indices in `Type i`, the tree and both
normal forms live in `Type (max u (i + 1))`. Dependent sums and products
remain in `Type i`. There is no cardinality bound by the original arities.
For example, distributing countably many binary disjunctions uses all of
`Nat → Bool` as the term index. We never enumerate this product.

Distribution constructs syntax without choosing witnesses. The evaluation
proof for DNF uses classical choice to assemble independent witnesses. The
dual CNF proof also uses classical negation. Realization uses the given
indices directly. No quotient by permutation or repetition is taken.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

universe u v i
variable {α : Type u} {β : Type v}

theorem eval_cnf (p : α → Prop) (t : Tree.{u,i} α) :
    evalCNF p (cnf t) ↔ Tree.eval p t :=
  Proofs.eval_cnf p t

theorem eval_dnf (p : α → Prop) (t : Tree.{u,i} α) :
    evalDNF p (dnf t) ↔ Tree.eval p t :=
  Proofs.eval_dnf p t

theorem cnf_map (f : α → β) (t : Tree.{u,i} α) :
    cnf (Tree.map f t) = map f (cnf t) :=
  Proofs.cnf_map f t

theorem dnf_map (f : α → β) (t : Tree.{u,i} α) :
    dnf (Tree.map f t) = map f (dnf t) :=
  Proofs.dnf_map f t

theorem eval_realizeCNF (p : α → Prop) (x : Form.{u,i} α) :
    Tree.eval p (realizeCNF x) ↔ evalCNF p x := Iff.rfl

theorem eval_realizeDNF (p : α → Prop) (x : Form.{u,i} α) :
    Tree.eval p (realizeDNF x) ↔ evalDNF p x := Iff.rfl

theorem realizeCNF_map (f : α → β) (x : Form.{u,i} α) :
    realizeCNF (map f x) = Tree.map f (realizeCNF x) := rfl

theorem realizeDNF_map (f : α → β) (x : Form.{u,i} α) :
    realizeDNF (map f x) = Tree.map f (realizeDNF x) := rfl

end Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm
