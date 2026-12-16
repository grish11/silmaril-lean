module

public import Silmaril.SSA.RuleCorrespondence.Defs

/-!
# The continuation test for base validity

New proofs of Neel Krishnaswami's *ssa-v2*, theory §6.6(d).
See `NOTICES/KrishnaswamiSSA`. The ordinary triple remains a premise
of the converse. The test can inspect an exit grade but cannot check
an arbitrary postcondition on the owned part.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref Nom
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {D s sQ sd : Finset 𝔸} {e : X → Fx} {p : Pred} {P : Set W} {Q : Set (X × W)} {c : I.T X}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

private theorem probe_support (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x) :
    FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (probe I e p) := by
  intro π _ x
  let _ : Nominal 𝔸 (I.ty .unit) := instNominalTyDen I.base .unit
  unfold probe
  rw [he]
  split
  · exact Tree.smul_ret _ _
  · rw [Tree.smul_bind, Model.smul_exhale, Assn.fam_smul]
    simp only [Tree.smul_ret]

private theorem probe_fault {x : X} (hx : ¬ (e x).has p) (w : W) :
    I.M.Faults (probe I e p x) w := by
  rw [probe, ite_eq_right hx]
  let _ : Nominal 𝔸 (I.ty .unit) := instNominalTyDen I.base .unit
  let f := (Assn.bot : Assn I [.unit]).fam PUnit.unit
  have emp : exhaleSet f w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨_, _, _, _, h, _⟩
    exact h
  let a : I.sig.Act := ⟨.inr (.exhale .unit), f⟩
  change I.M.Faults (Tree.bind (Tree.op a) (fun _ => Tree.ret x)) w
  rw [Tree.op, Tree.bind_node]
  refine ⟨_, w, _, _, .refl _ _, rfl, ?_⟩
  change orFault (exhaleSet f w) = none
  simp [orFault, emp]

private theorem safe (h : I.M.Psi p D c P) {a g w : W} (ha : a ∈ P) (hj : SepAlg.Join a g w) :
    ¬ I.M.Faults c w := by
  cases p <;> exact (h a ha g w hj).1

include hE hI hW

/-- No condition on the continuation at exits lacking the predicate.
For nonblocking its known names include the support of the exit. -/
theorem continuation {κ : X → I.T Y} (hc : Supports (↑s : Set 𝔸) c)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x)
    (h : I.M.Psi p D c P ∧ I.M.Triple c P (Fx.restr Q e p))
    (hk : FunSupports (↑sd : Set 𝔸) κ)
    (hk' : ∀ x, (e x).has p → I.M.Psi p (D ∪ supp x) (κ x) {w | (x, w) ∈ Q}) :
    I.M.Psi p D (Tree.bind c κ) P := by
  refine Machine.Psi.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    hW hc hk (Fx.supports_restr hQ he) h.2 h.1 fun x => ?_
  exact Machine.Psi.of_forall fun w hw => ⟨_, hk' x hw.2, hw.1⟩

/-- Given the ordinary triple, one equivariant continuation detects exactly
the extra clause of `HoldsL` for the specified predicate. -/
theorem clause_iff_probe (hc : Supports (↑s : Set 𝔸) c)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x)
    (ht : I.M.Triple c P Q) :
    (I.M.Psi p D c P ∧ I.M.Triple c P (Fx.restr Q e p)) ↔
      I.M.Psi p D (Tree.bind c (probe I e p)) P := by
  have hd := probe_support (I := I) (p := p) he
  constructor
  · intro h
    apply continuation hE hI hW hc hQ he h hd
    intro x hx
    rw [probe, ite_eq_left hx]
    exact (Machine.Holds.ret .part Fx.one _ hQ Finset.subset_union_right
      (fun _ hw => hw)).psi (Fx.has_one p)
  · intro h
    have hr : I.M.Triple c P (Fx.restr Q e p) := by
      intro a ha g w hj
      obtain ⟨hn, hex⟩ := ht a ha g w hj
      refine ⟨hn, fun B x w' hx => ?_⟩
      have hp : (e x).has p := by
        by_contra hn'
        exact safe h ha hj (Machine.Halts.bind_right hd hx (Finset.disjoint_empty_right B)
          (probe_fault hn' w'))
      obtain ⟨C, y, b, v, eq, hg, ⟨t, hsup, hdis⟩, hjoin, hpost⟩ := hex B x w' hx
      refine ⟨C, y, b, v, eq, hg, ⟨t, Fx.supports_restr hsup he, hdis⟩, hjoin, hpost, ?_⟩
      obtain ⟨π, hπ, _⟩ := Res.mk_eq_mk.mp eq
      have hy : π • x = y := congrArg Prod.fst hπ
      rwa [← hy, he]
    have hag : I.M.Agree (Tree.bind c (probe I e p)) (Tree.bind c Tree.ret) P := by
      apply Machine.Agree.bind (Machine.withGhost_equivariant hE)
        (Machine.withGhost_noInvent hI hW) hc hc hd (sd' := ∅)
        (fun π _ x => Tree.smul_ret π x) (Fx.supports_restr hQ he) hr (fun _ _ _ _ _ => rfl)
      intro x w hw _ _ _
      rw [probe, ite_eq_left hw.2]
    rw [Tree.bind_ret] at hag
    exact ⟨Machine.Psi.of_agree (Machine.withGhost_equivariant hE) hW h hag, hr⟩

/-- Only the ordinary triple changes with the mode. -/
theorem holdsL_iff_probes {m : Mode} {φ : Fx} (hc : Supports (↑s : Set 𝔸) c)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = e x) :
    I.M.HoldsL m φ D c P Q e ↔
      I.M.TripleM m c P Q ∧ ∀ p, φ.has p → I.M.Psi p D (Tree.bind c (probe I e p)) P := by
  constructor
  · exact fun h => ⟨h.1, fun p hp => (clause_iff_probe hE hI hW hc hQ he h.triple).mp (h.2 p hp)⟩
  · rintro ⟨ht, hp⟩
    have h : I.M.Triple c P Q := by cases m <;> [exact ht; exact ht.1]
    exact ⟨ht, fun p hπ => (clause_iff_probe hE hI hW hc hQ he h).mpr (hp p hπ)⟩

variable {Γ : Ctx S} {l k : S.LTy} {m : Mode} {L : LTyR I Γ l}

/-- Theory §6.6(d), for the actual denotation at each environment. -/
theorem validReg_iff_probes {r : RTm I Γ l .reg} {A : Assn I Γ} {φ : Fx} :
    ValidReg m L r A φ ↔ ∀ γ,
      I.M.TripleM m (r.den γ) (A.sat γ) (L.post γ) ∧
        ∀ p, φ.has p → I.M.Psi p (supp γ) (Tree.bind (r.den γ) (probe I L.fx p)) (A.sat γ) := by
  exact forall_congr' fun γ => holdsL_iff_probes hE hI hW
    (r.supports_den γ) (L.supports_post γ) L.fx_inv

/-- The same test for every entry of a label term, including a recursive record. -/
theorem validLab_iff_probes {t : RTm I Γ l (.lab k)} {K : LTyR I Γ k} :
    ValidLab m L t K ↔ ∀ γ x,
      I.M.TripleM m (t.den γ x) (K.at γ x) (L.post γ) ∧
        ∀ p, (K.fx x).has p → I.M.Psi p (supp γ ∪ supp x)
          (Tree.bind (t.den γ x) (probe I L.fx p)) (K.at γ x) := by
  refine forall_congr' fun γ => forall_congr' fun x => holdsL_iff_probes hE hI hW
    (s := supp γ ∪ supp x) ?_ (L.supports_post γ) L.fx_inv
  intro π hπ
  rw [t.funSupports_den γ π (fun a ha => hπ a (Finset.mem_union_left _ ha)),
    smul_eq_of_fixes_supp (fun a ha => hπ a (Finset.mem_union_right _ ha))]

end SSA.RuleCorrespondence.Proofs
