module

public import Silmaril.SSA.ContextsComparison.Motion.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Inhale
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Exhale

/-! # Exchange and absorption of havoc along moving frames -/

public section

namespace SSA.ContextsComparison.Motion.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
variable {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] {M : Machine 𝔸 S W}

local notation "G" => ghostSig 𝔸 S El W
local notation "gm" => Machine.withGhostT El M

variable {a : (ghostSig 𝔸 S El W).Act} {i : I} {Q : Fam 𝔸 (El i) W}
  {D : Finset 𝔸} {h p u : W}

section Helpers

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {a' : (ghostSig 𝔸 S El W).Act}
  {c c' : Tree (ghostSig 𝔸 S El W).R X} {k : X → Tree (ghostSig 𝔸 S El W).R Y}

theorem sup_two (ha : supp a ⊆ D) (hb : supp a' ⊆ D) {f : (G).R a → (G).R a' → X}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) :
    Supports (↑D : Set 𝔸) (two a a' f) :=
  supports_mono (Finset.union_subset ha hb) (supports_two hf)

theorem sup_finish (hQ : supp Q ⊆ D) :
    FunSupports (↑D : Set 𝔸) (fun x : X => Tree.bind (inhaleT S i Q) fun _ => Tree.ret x) := by
  intro π hp x
  rw [Tree.smul_bind, supports_inhaleT hQ π hp]
  simp only [Tree.smul_ret]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem sup_bind (sc : Supports (↑D : Set 𝔸) c) (sk : FunSupports (↑D : Set 𝔸) k) :
    Supports (↑D : Set 𝔸) (Tree.bind c k) := by
  simpa only [Set.union_self] using Tree.supports_bind sc sk

private theorem post (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (sc : Supports (↑D : Set 𝔸) c) (sc' : Supports (↑D : Set 𝔸) c') (sh : supp h ⊆ D)
    (sk : FunSupports (↑D : Set 𝔸) k) (e : (gm).AgreeNom D c c' h) :
    (gm).AgreeNom D (Tree.bind c k) (Tree.bind c' k) h :=
  AgreeNom.bind hE hI hW sc sc' sh sk sk e (fun _ _ _ => .refl _ _ _)

private theorem pre (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (sa : supp a ⊆ D) (sh : supp h ⊆ D) (sc : Supports (↑D : Set 𝔸) c) (sc' : Supports (↑D : Set 𝔸) c')
    (e : ∀ g w w' r B x, Join h g w → (gm).Step (Tree.op a) w B (Tree.ret x) w' → Join r g w' →
      (gm).AgreeNom (D ∪ supp x ∪ supp r) c c' r) :
    (gm).AgreeNom D (Tree.bind (Tree.op a) fun _ => c) (Tree.bind (Tree.op a) fun _ => c') h := by
  have s := Tree.supports_op (supports_mono sa (supp_supports a))
  refine AgreeNom.bind hE hI hW s s sh (fun π hp _ => sc π hp) (fun π hp _ => sc' π hp)
    (.refl _ _ _) ?_
  rintro x r ⟨E, _, _, _, _, _, _, _, _, _, _, ex⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, j, step, j', _, ret, _⟩ :=
    ex.of_op_bind (Tree.bind_ret _).symm
  obtain ⟨_, rfl, rfl⟩ := ret.of_ret
  exact e _ _ _ _ _ _ j step j'

end Helpers

private noncomputable abbrev tailAct (q : Fam 𝔸 (El i) W) (b : (G).Act) :=
  two b (inhA S i q) fun x _ => x

private noncomputable abbrev middle (q : Fam 𝔸 (El i) W) (b : (G).Act) :=
  Tree.bind (exhaleT S i q) fun _ => tailAct q b

private theorem tail_support (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) :
    Supports (↑D : Set 𝔸) (tailAct Q a) := by
  refine sup_two ha ?_ (fun _ _ _ => rfl)
  rw [ActSig.supp_act]
  exact hQ

private theorem exhale_first (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (middle Q a) (after Q (Tree.op a)) h := by
  have nq : supp (exhA S i Q) ⊆ D := by rw [ActSig.supp_act]; exact hQ
  have e := exchange_exhale hW hE hI la nb hd hp j ok hQ ha hh
  have z := post hW hE hI (sup_two nq ha (fun _ _ _ => rfl)) (sup_two ha nq (fun _ _ _ => rfl))
    hh (sup_finish hQ) e
  simp only [two, Tree.bind_assoc, Tree.ret_bind] at z
  exact z

/-- Concurrent §4.8, commute-havoc. The family determines the split,
and the local action is defined on the remainder. Responses are nonempty
when defined. The action never creates room for an incompatible frame. -/
theorem commute (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty) (nf : NoFree gm a)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (before Q (Tree.op a)) (after Q (Tree.op a)) h := by
  have nq : supp (exhA S i Q) ⊆ D := by rw [ActSig.supp_act]; exact hQ
  have sa := Tree.supports_op (supports_mono ha (supp_supports a))
  have sc : Supports (↑D : Set 𝔸) (Tree.bind (inhaleT S i Q) fun _ => Tree.op a) :=
    sup_bind (supports_inhaleT hQ) (fun π hπ _ => sa π hπ)
  refine AgreeNom.trans ?_ (exhale_first hW hE hI la nb hd hp j ok hQ ha hh)
  refine pre hW hE hI nq hh sc (tail_support hQ ha) ?_
  intro g w w' r B y hj step hj'
  obtain ⟨_, hp', j', _⟩ := exhale_step_part hW hd hj step hj'
  obtain rfl := (hd j j' hp hp').2
  have mono : D ⊆ D ∪ supp y ∪ supp u := Finset.subset_union_left.trans Finset.subset_union_left
  have e := exchange_inhale hW hI la nf ok (hQ.trans mono) (ha.trans mono) Finset.subset_union_right
  simp only [two, Tree.bind_ret] at e
  exact e

theorem sup_before {X : Type} [Nominal 𝔸 X] {c : Tree (G).R X}
    (hQ : supp Q ⊆ D) (hc : Supports (↑D : Set 𝔸) c) : Supports (↑D : Set 𝔸) (before Q c) :=
  sup_bind (supports_exhaleT hQ) fun π hπ _ =>
    sup_bind (supports_inhaleT hQ) (fun τ hτ _ => hc τ hτ) π hπ

theorem sup_after {X : Type} [Nominal 𝔸 X] {c : Tree (G).R X}
    (hQ : supp Q ⊆ D) (hc : Supports (↑D : Set 𝔸) c) : Supports (↑D : Set 𝔸) (after Q c) := by
  refine sup_bind hc fun π hπ x => ?_
  unfold before
  rw [Tree.smul_bind, supports_exhaleT hQ π hπ]
  congr 1
  funext y
  exact sup_finish hQ π hπ x

private theorem inside {X : Type} [Nominal 𝔸 X] {c c' : Tree (G).R X}
    (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h)
    (hQ : supp Q ⊆ D) (hh : supp h ⊆ D) (sc : Supports (↑D : Set 𝔸) c) (sc' : Supports (↑D : Set 𝔸) c')
    (e : ∀ D' p' h' x', D ⊆ D' → supp h' ⊆ D' → p' ∈ Q.sat x' → Join u p' h' →
      (gm).AgreeNom D' c c' h') :
    (gm).AgreeNom D (before Q c) (before Q c') h := by
  have nq : supp (exhA S i Q) ⊆ D := by rw [ActSig.supp_act]; exact hQ
  have nq' : supp (inhA S i Q) ⊆ D := by rw [ActSig.supp_act]; exact hQ
  refine pre hW hE hI nq hh
    (sup_bind (supports_inhaleT hQ) (fun π hπ _ => sc π hπ))
    (sup_bind (supports_inhaleT hQ) (fun π hπ _ => sc' π hπ)) ?_
  intro g w w' r B y hj step hj'
  obtain ⟨_, hp', j', _⟩ := exhale_step_part hW hd hj step hj'
  obtain rfl := (hd j j' hp hp').2
  have mono : D ⊆ D ∪ supp y ∪ supp u := Finset.subset_union_left.trans Finset.subset_union_left
  refine pre hW hE hI (nq'.trans mono) Finset.subset_union_right (supports_mono mono sc)
    (supports_mono mono sc') ?_
  intro _ _ _ _ _ _ hj step hj'
  obtain ⟨_, hp'', j'', _⟩ := inhale_step_part hW hj step hj'
  exact e _ _ _ _ (mono.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    Finset.subset_union_right hp'' j''

/-- Concurrent §4.8, havoc-past. The second havoc absorbs the first
even if the intervening action frees. W2 permits renaming a temporary
replacement of the original part. -/
theorem past (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hE : (gm).Equivariant)
    (hI : M.NoInvent) (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (before Q (after Q (Tree.op a))) (after Q (Tree.op a)) h := by
  have hi : (gm).NoInvent := withGhostT_noInvent hI hW
  have st := tail_support hQ ha
  have sm : Supports (↑D : Set 𝔸) (middle Q a) :=
    sup_bind (supports_exhaleT hQ) (fun π hπ _ => st π hπ)
  have sa := Tree.supports_op (supports_mono ha (supp_supports a))
  have e := inside hW hE hi hd hp j hQ hh (sup_after hQ sa) sm fun _ _ _ _ mono sh mem join =>
    (exhale_first hW hE hi la nb hd mem join ok (hQ.trans mono) (ha.trans mono) sh).symm
  refine e.trans (AgreeNom.trans ?_ (exhale_first hW hE hi la nb hd hp j ok hQ ha hh))
  have su : supp (𝔸 := 𝔸) () ⊆ D := supp_subset (fun _ _ => rfl)
  have collapse := agreeNom_havoc_exhale hI hW hW2 (fun x _ mem => ⟨x, mem⟩) hd hd
    hQ hQ hh su (show h ∈ star (Q.sat x) Set.univ from ⟨p, u, hp, trivial, join_comm j⟩)
  have z := post hW hE hi (supports_havoc_exhale_ret hQ hQ su) (supports_exhale_ret hQ su)
    hh (k := fun _ => tailAct Q a) (fun π hπ _ => st π hπ) collapse
  simp only [Tree.bind_assoc, Tree.ret_bind] at z
  exact z

end SSA.ContextsComparison.Motion.Proofs
