module

public import Silmaril.SSA.QuotientIteration.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Thms
import Silmaril.Proofs.SSA.QuotientIteration.Safety

public section

namespace Silmaril.SSA.QuotientIteration.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (H : Hypotheses M sem) {f : Arrow M sem X (Y ⊕ X)} {g : Arrow M sem Z (Y ⊕ Z)}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    {b : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ Z)}
    {t : Z → X} {ht : FsFun 𝔸 t} {s : Finset 𝔸}
    {J₀ : Set (Z × Part 𝔸 W F)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W F)}

private theorem round_at (ha : Lift f.run a) (hb : Lift g.run b) {z : Z}
    (sq : f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) {D : Finset 𝔸}
    (ka : Supports (↑D : Set 𝔸) (a (t z)).val)
    (kb : Supports (↑D : Set 𝔸) (Tree.bind (b z).val (Tree.rmap t))) (p : Part 𝔸 W F) :
    Pool.Equiv M sem D (Tree.bind (b z).val (Tree.rmap t)) (a (t z)).val p := by
  let ren : Y ⊕ Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X) :=
    Sum.elim (fun y => FsTree.ret (.inl y)) (fun z => FsTree.ret (.inr (t z)))
  have hr : Lift (Arrow.rename (M := M) (sem := sem) t ht).run ren :=
    Lift.elim (Lift.pure ..) (Lift.pure ..)
  have val : (FsTree.bind (b z) ren).val = Tree.bind (b z).val (Tree.rmap t) := by
    rw [FsTree.bind_val _ hr.1]
    congr 1
    funext v
    cases v <;> rfl
  have h := (Lift.seq H hb hr).2 z
  rw [← val] at kb ⊢
  exact equiv_at H h.1 (ha.2 _).1 (h.2.trans (sq.symm.trans (ha.2 _).2.symm)) kb ka p

private theorem rounds {J : Finset 𝔸 → Set (Z × Part 𝔸 W F)}
    (ha : Lift f.run a) (hb : Lift g.run b)
    (U : Pool.UnifHyp M sem J J' s (fun z => (b z).val) (fun x => (a x).val) t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (D : Finset 𝔸) (z : Z) (p : Part 𝔸 W F) (hs : s ⊆ D)
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 F S).R Z)) (hm : (z, p) ∈ J D) :
    Pool.Equiv M sem D (Tree.bind (b z).val (Tree.rmap t)) (a (t z)).val p :=
  round_at H ha hb (sq z) (U.hcs'.apply_of hs (U.hτs.apply_of hs (Tree.supports_ret_iff.mp hz)))
    (U.safe_rmap hs (U.hc D z p hs hz hm)).supports p

theorem dagger_of_invariant (ha : Lift f.run a) (hb : Lift g.run b)
    (U : Pool.UnifHyp M sem (Machine.namesPost J₀) J' s (fun z => (b z).val) (fun x => (a x).val) t)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ s, π i = i) → ∀ z p, (z, p) ∈ J₀ → (π • z, π • p) ∈ J₀)
    (names : Pool.KeepsNames s J₀ t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) (initial : (z, emp) ∈ J₀) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z := by
  rw [← ((Lift.dagger H ha).2 (t z)).2, ← ((Lift.dagger H hb).2 z).2]
  symm
  apply eq_of_equiv_emp H (D := s ∪ supp z)
  rw [FsTree.dagger_val ha.1, FsTree.dagger_val hb.1]
  exact Pool.Equiv.unif U stable names (rounds H ha hb U sq) Finset.subset_union_left
    (Tree.supports_ret_iff.mpr ((supp_supports z).mono (by simp))) ⟨initial, by simp [supp_emp]⟩

private theorem common (ha : Lift f.run a) (hb : Lift g.run b) (ht : FsFun 𝔸 t) (s : Finset 𝔸) :
    ∃ d : Finset 𝔸, s ⊆ d ∧ FunSupports (↑d : Set 𝔸) (fun x => (a x).val) ∧
      FunSupports (↑d : Set 𝔸) (fun z => (b z).val) ∧ FunSupports (↑d : Set 𝔸) t := by
  obtain ⟨d₁, h₁⟩ := ha.1
  obtain ⟨d₂, h₂⟩ := hb.1
  obtain ⟨d₃, h₃⟩ := ht
  change FunSupports (↑d₃ : Set 𝔸) t at h₃
  exact ⟨s ∪ (d₁ ∪ d₂ ∪ d₃), Finset.subset_union_left, h₁.mono (by grind),
    h₂.mono (by grind), h₃.mono (by grind)⟩

include H in
private theorem baseHyp (ha : Lift f.run a) (hb : Lift g.run b)
    (ka : FunSupports (↑s : Set 𝔸) (fun x => (a x).val))
    (kb : FunSupports (↑s : Set 𝔸) (fun z => (b z).val)) (kt : FunSupports (↑s : Set 𝔸) t) :
    Pool.UnifHyp M sem (fun _ => Set.univ) (fun _ => Set.univ) s
      (fun z => (b z).val) (fun x => (a x).val) t :=
  ⟨H.w1, H.persistent, H.equivariant, H.noInvent, H.formulas, fun _ _ _ => subset_rfl,
    fun _ _ _ => subset_rfl, kb, ka, kt, fun _ z p hs hz _ =>
      (safe_at H (hb.2 z).1 (kb.apply_of hs (Tree.supports_ret_iff.mp hz)) p).conseq
        (fun _ => post_univ) (fun _ => subset_rfl), fun _ x p hs hx _ =>
      (safe_at H (ha.2 x).1 (ka.apply_of hs (Tree.supports_ret_iff.mp hx)) p).conseq
        (fun _ => post_univ) (fun _ => subset_rfl), fun _ _ _ _ => trivial⟩

theorem dagger_compare (ha : Lift f.run a) (hb : Lift g.run b)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) (z : Z) :
    ∃ D, ∀ p, Pool.Le M sem D (FsTree.dagger a (t z)).val (FsTree.dagger b z).val p ∧
      Pool.ShowsFinS M sem (fun _ => ∅) D (FsTree.dagger b z).val (FsTree.dagger a (t z)).val p := by
  obtain ⟨d, hd, ka, kb, kt⟩ := common ha hb ht (supp z)
  have U := baseHyp H ha hb ka kb kt
  refine ⟨d, fun p => ?_⟩
  rw [FsTree.dagger_val ha.1, FsTree.dagger_val hb.1]
  have hz : Supports (↑d : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 F S).R Z) :=
    Tree.supports_ret_iff.mpr ((supp_supports z).mono (Finset.coe_subset.mpr hd))
  have e := rounds H ha hb U sq
  exact ⟨Pool.Le.unif' U (fun D x p h k m => (e D x p h k m).2) Finset.Subset.rfl hz trivial,
    (Pool.showsFin_unif_equiv U e Finset.Subset.rfl hz trivial).1⟩

-- The name restriction in the source invariant is automatic. Apply
-- SafeD.names to the constant postcondition and weaken on left exits.
include H in
private theorem namesRound
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ s, π i = i) → ∀ z p, (z, p) ∈ J₀ → (π • z, π • p) ∈ J₀)
    {D : Finset 𝔸} {p : Part 𝔸 W F} {m : Tree (thrSigF 𝔸 F S).R (Y ⊕ Z)}
    (hs : s ⊆ D) (hp : supp p ⊆ D) (h : M.SafeD sem (fun _ => sumPost Set.univ J₀) (fun _ => ∅) D m p) :
    M.SafeD sem (fun G => sumPost Set.univ (Machine.namesPost J₀ G)) (fun _ => ∅) D m p := by
  have known : Supports (↑D : Set 𝔸) (sumPost (Set.univ : Set (Y × Part 𝔸 W F)) J₀) := by
    apply supports_set
    rintro π hπ ⟨y | z, r⟩ hr
    · trivial
    · exact stable π (fun i hi => hπ i (hs hi)) z r hr
  have safe := h.names (S₀ := ∅) H.equivariant H.w1 H.formulas known
    (supports_set fun _ _ _ no => no.elim) h.supports hp
  apply safe.conseq _ (fun _ _ no => no.1)
  rintro _ ⟨y | z, r⟩ hr
  · trivial
  · exact hr

theorem dagger_of_preserved (ha : Lift f.run a) (hb : Lift g.run b)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ s, π i = i) → ∀ z p, (z, p) ∈ J₀ → (π • z, π • p) ∈ J₀)
    (names : Pool.KeepsNames s J₀ t)
    (step : ∀ (D : Finset 𝔸) z p, s ⊆ D → Supports (↑D : Set 𝔸) z →
      Supports (↑D : Set 𝔸) (b z).val → (z, p) ∈ J₀ →
      M.SafeD sem (fun _ => sumPost Set.univ J₀) (fun _ => ∅) D (b z).val p)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z)
    (z : Z) (initial : (z, emp) ∈ J₀) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z := by
  obtain ⟨d, hd, ka, kb, kt⟩ := common ha hb ht s
  have U := baseHyp H ha hb ka kb kt
  have V : Pool.UnifHyp M sem (Machine.namesPost J₀) (fun _ => Set.univ) d
      (fun i => (b i).val) (fun x => (a x).val) t :=
    { U with
      hJ := fun _ _ h _ m => ⟨m.1, m.2.trans h⟩
      hc := fun D i p hs hi hm => namesRound H stable (hd.trans hs) hm.2
        (step D i p (hd.trans hs) (Tree.supports_ret_iff.mp hi)
          (kb.apply_of hs (Tree.supports_ret_iff.mp hi)) hm.1)
      hτJ := fun _ _ _ _ => trivial }
  apply dagger_of_invariant H ha hb V (fun π fix => stable π fun i hi => fix i (hd hi)) _ sq z initial
  exact fun i p m => (names i p m).trans (Finset.union_subset_union_left
    (Finset.union_subset_union_left hd))

theorem dagger_keepsNames (names : Pool.KeepsNames (W := W) (Fml := F) s Set.univ t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) (z : Z) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z :=
  dagger_of_preserved H f.rep_spec g.rep_spec (fun _ _ _ _ _ => trivial) names
    (fun _ i p _ _ k _ => (safe_at H (g.rep_spec.2 i).1 k p).conseq
      (fun _ => post_univ) (fun _ => subset_rfl)) sq z trivial

end Silmaril.SSA.QuotientIteration.Proofs
