module

public import Silmaril.Proofs.SSA.FixIgnores.Havoc

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

/-- Peel a single action from an actual run, keeping the concrete states
and representatives used by the run. -/
private theorem first_op {S₀ : ActSig} [∀ a, Nominal 𝔸 (S₀.Arg a)] [∀ a, Nominal 𝔸 (S₀.Ret a)]
    {M : Machine 𝔸 S₀ W} {X : Type} [Nominal 𝔸 X] {a : S₀.Act} {d : S₀.R a → Tree S₀.R X}
    {w v : W} {B : Finset 𝔸} {x : X} (he : M.Exits (Tree.bind (Tree.op a) d) w B x v) :
    ∃ b u B₁ B₂, M.Exits (Tree.op a) w B₁ b u ∧ M.Exits (d b) u B₂ x v ∧ B = B₁ ∪ B₂ := by
  rw [← Tree.node_eq_bind] at he
  rcases he.inv with ⟨h, _⟩ | ⟨B₁, _, u, B₂, step, rest, hBs⟩
  · exact (Tree.ret_ne_node _ _ _ h.symm).elim
  obtain ⟨a', κ, O, b, hc, ha, hb, hs, ⟨s, hnode, hd⟩, hw, rfl⟩ := step
  have e : a = a' := Tree.node_act_inj hc
  subst a'
  have e' : d = κ := Tree.node_inj hc
  subst κ
  have hf := hd.mono_right (supp_subset (Tree.supports_node_act hnode))
  exact ⟨b, u, B₁, B₂, Machine.exits_op_iff.mpr ⟨O, ha, hb, hs, hf, hw⟩, rest, hBs⟩

/-- The argument is unchanged and the two whole states have the same
remainder after removing their respective Q-parts. These are literal
equalities for the representatives used by the run. -/
theorem entry_remainder {Q : Assn I (A :: Γ)} (hW1 : NomSepAlg.W1 𝔸 W) (hd : Precise Q)
    {γ : I.env Γ} {x z : I.ty A} {w v : W} {B : Finset 𝔸}
    (hex : I.M.Exits ((entry Q).den γ x) w B z v) :
    z = x ∧ ∃ u p q, Join u p w ∧ Join u q v ∧ p ∈ Q.sat (γ, x) ∧ q ∈ Q.sat (γ, x) ∧
      supp (𝔸 := 𝔸) q ⊆ supp γ ∪ supp x ∪ B := by
  let T := (Q.wk (A := .unit)).fam (γ, x)
  rw [entry, den_hv', Model.havocT, Tree.bind_assoc] at hex
  obtain ⟨b, u, _, _, he, h, eu⟩ := first_op (a := exhA (actSigOf S I.base) (.unit : S.Ty) T) hex
  obtain ⟨c, y, B₂, _, hi, hret, ey⟩ := first_op (a := inhA (actSigOf S I.base) (.unit : S.Ty) T) h
  obtain ⟨_, zx, vy⟩ := I.M.exits_ret_iff.mp hret
  subst y
  obtain ⟨O, heq, hb, hs, _⟩ := Machine.exits_op_iff.mp he
  change orFault (exhaleSet (A := I.ty .unit) T w) = some O at heq
  unfold orFault at heq
  split at heq
  · cases heq
  obtain rfl := Option.some.inj heq
  obtain ⟨p, hp, jp, _⟩ := exhaleSet_mk (A := I.ty .unit) hW1 (hd (γ, x)) hb hs
  obtain ⟨O', hiq, hc, hs', ht, hu⟩ := Machine.exits_op_iff.mp hi
  change some (inhaleSet (A := I.ty .unit) T u) = some O' at hiq
  obtain rfl := Option.some.inj hiq
  have he : supp (𝔸 := 𝔸) (inhA (actSigOf S I.base) (.unit : S.Ty) T) = supp T := ActSig.supp_act _
  rw [he] at ht
  obtain ⟨q, hq, jq, hb₂⟩ := inhaleSet_mk (A := I.ty .unit) hW1 hc hs'
    (Finset.disjoint_union_right.mpr ⟨hu, ht⟩)
  refine ⟨zx, u, p, q, jp, jq, hp, hq, ?_⟩
  have sub : supp (𝔸 := 𝔸) T ⊆ supp γ ∪ supp x := by
    rw [← supp_cons γ x]
    exact (Q.wk (A := .unit)).supp_fam (γ, x)
  have priv : B₂ ⊆ B := by
    rw [eu, ey]
    exact Finset.subset_union_left.trans Finset.subset_union_right
  intro a ha
  by_cases hf : a ∈ supp (𝔸 := 𝔸) T
  · exact Finset.mem_union_left _ (sub hf)
  · apply Finset.mem_union_right
    apply priv
    change I.ty .unit at c
    rw [hb₂, supp_prod]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha, hf⟩

variable {Q : Assn I (A :: Γ)} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hd : Precise Q)
include hE hI hW1 hd

/-- Exhaling a precise part returns the unique remainder with no
restricted name. A following computation depends only on that remainder. -/
theorem out_hv (t : RTm I Γ l (.lab (.arr A))) (γ : I.env Γ) (x : I.ty A)
    {p u w : W} (hp : p ∈ Q.sat (γ, x)) (j : Join u p w) :
    I.M.out ((hv Q t).den γ x) w =
      I.M.out (Tree.bind (I.inhale .unit ((Q.wk (A := .unit)).fam (γ, x))) (fun _ => t.den γ x)) u := by
  let T := (Q.wk (A := .unit)).fam (γ, x)
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  rw [den_hv', Model.havocT, Tree.bind_assoc]
  refine Machine.out_op_bind_uniq hM hN (sd := supp (𝔸 := 𝔸) γ ∪ supp x)
    (a := exhA (actSigOf S I.base) (.unit : S.Ty) T) (x := (PUnit.unit : I.ty .unit)) ?_ ?_
  · have ht := (t.funSupports_den γ).apply x
    have hi := supports_inhale (Q.wk (A := .unit)) (γ, x)
    rw [supp_cons] at hi
    have hs := Tree.supports_bind hi (d := fun _ => t.den γ x) (fun π hπ _ => ht π hπ)
    rw [Set.union_self] at hs
    exact fun π hπ _ => hs π hπ
  · change orFault (exhaleSet (A := I.ty .unit) T w) = _
    rw [exhaleSet_eq (hd (γ, x)) j (e := PUnit.unit) hp hW1, orFault_singleton]
    rfl

/-- For *each* concrete successor, havoc followed by the same label
has the same observations there as at the initial state. -/
theorem out_reset (t : RTm I Γ l (.lab (.arr A))) {γ : I.env Γ}
    {x z : I.ty A} {w v : W} {B : Finset 𝔸} (ex : I.M.Exits ((entry Q).den γ x) w B z v) :
    I.M.out ((hv Q t).den γ x) w = I.M.out ((hv Q t).den γ z) v := by
  obtain ⟨rfl, _, _, _, a, b, p, q, _⟩ := entry_remainder hW1 hd ex
  rw [out_hv hE hI hW1 hd t γ _ p a, out_hv hE hI hW1 hd t γ _ q b]

end Silmaril.SSA.FixIgnores.Proofs
