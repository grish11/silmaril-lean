module

public import Silmaril.Proofs.SSA.FixIgnores.Labels
public import Silmaril.Proofs.SSA.FixIgnores.Reset

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

variable {P Q : Assn I (A :: Γ)} {L : LTyR I Γ l} {K : LTyR I Γ k}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hd : Precise Q)
include hE hI hW1 hW2 hd

/-- In addition to progress, the semantic nb predicate bounds the
visible names of every local output after removing the original frame. -/
theorem entry_nb (γ : I.env Γ) (x : I.ty A) :
    I.M.Nb (supp γ ∪ supp x) ((entry Q).den γ x) ((inv P Q).at γ x) := by
  intro h hh g w j
  have tot := entry_total (P := P) hE hI hW1 hW2 hd γ x
  have nf := (tot.1 h hh g w j).1
  obtain ⟨nd, nb⟩ := tot.2 h hh g w j
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  obtain ⟨_, _, _, he⟩ := Machine.exists_exit hN (((entry Q).funSupports_den γ).apply x) nf nb nd
  refine ⟨nf, .inr ⟨_, _, _, _, he, rfl⟩, ?_⟩
  intro B z v ex _
  obtain ⟨ez, u, p, q, jp, jq, hp, _, bound⟩ := entry_remainder hW1 hd ex
  obtain ⟨a, b, _, hb, ab⟩ := hh
  obtain ⟨ag, hag, bg⟩ := join_assoc (join_comm ab) j
  have eq := (hd (γ, x) (a₁ := .unit) (a₂ := .unit) (join_comm bg) jp hb hp).2
  subst u
  obtain ⟨h', aq, j'⟩ := join_assoc (join_comm hag) jq
  refine ⟨h', join_comm j', ?_⟩
  subst z
  rw [supp_prod, hW1 _ _ _ aq, hW1 _ _ _ ab]
  exact Finset.union_subset
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (Finset.union_subset
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
      (bound.trans (Finset.union_subset_union_left Finset.subset_union_left)))

end Silmaril.SSA.FixIgnores.Proofs
