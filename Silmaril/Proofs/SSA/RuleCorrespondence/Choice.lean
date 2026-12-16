module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# Refinement by binary choice in the base calculus

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md`
§4.11, building on his `Ref.AgreeReg.det`. See `NOTICES/KrishnaswamiSSA`.
This result concerns fixed-frame observations and semantic equality.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)

private abbrev bit (S : Sig) : S.Ty := .sum .unit .unit

private theorem coin_exits (hW : NomSepAlg.W1 𝔸 W) (γ : I.env Γ) (w w' : W)
    (B : Finset 𝔸) (x : I.ty (bit S)) :
    I.M.Exits (I.inhale (bit S) (Assn.emp.fam γ)) w B x w' ↔ B = ∅ ∧ w' = w := by
  let f := (Assn.emp : Assn I (bit S :: Γ)).fam γ
  let a := inhA (actSigOf S I.base) (bit S) f
  have hx : supp (𝔸 := 𝔸) (x, (emp : W)) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun π _ => by
      change (π • x, π • (emp : W)) = _
      rw [NomSepAlg.smul_emp]
      cases x <;> rfl)
  refine (Machine.exits_op_iff (M := I.M) (a := a)).trans ?_
  constructor
  · rintro ⟨O, he, ho, hb, hd, hu⟩
    obtain rfl : O = inhaleSet f w := Option.some.inj he.symm
    rw [ActSig.supp_act] at hd
    obtain ⟨_, rfl, hj, hB⟩ := inhaleSet_mk hW ho hb (Finset.disjoint_union_right.mpr ⟨hu, hd⟩)
    rw [hx, Finset.empty_sdiff] at hB
    exact ⟨hB, join_func hj (join_emp w)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨inhaleSet f w', rfl, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _⟩
    change Res.mk ∅ (x, w') ∈ inhaleSet (A := I.ty (bit S)) f w'
    refine ⟨x, emp, _, rfl, join_emp _, ?_, ?_⟩
    · rw [hx, Finset.empty_sdiff]
      exact Finset.disjoint_empty_left _
    · rw [hx, Finset.empty_sdiff]

private theorem branch {A B : S.Ty} (r s : RTm I Γ l .reg) (γ : I.env Γ)
    (x : I.ty (.sum A B)) :
    (RTm.case (.var .z) (r.wk (A := .sum A B)).wk (s.wk (A := .sum A B)).wk).den (γ, x) =
      Sum.elim (fun _ => r.den γ) (fun _ => s.den γ) x := by
  rw [RTm.den, I.val_var, show I.var (.z : Var (.sum A B :: Γ) _) (γ, x) = x from rfl]
  cases x <;> simp only [Sum.elim] <;> rw [RTm.den_wk, RTm.den_wk]

include hE hW

/-- The ghost choice takes a union for each observation separately, even
before applying the convention giving faults priority. -/
theorem choice_runs (r s : RTm I Γ l .reg) (γ : I.env Γ) (w : W) :
    let t := (RTm.choice r s).den γ
    (I.M.Faults t w ↔ I.M.Faults (r.den γ) w ∨ I.M.Faults (s.den γ) w) ∧
    (∀ o, I.M.ExitsTo t w o ↔ I.M.ExitsTo (r.den γ) w o ∨ I.M.ExitsTo (s.den γ) w o) ∧
    (I.M.Diverges t w ↔ I.M.Diverges (r.den γ) w ∨ I.M.Diverges (s.den γ) w) := by
  let f := (Assn.emp : Assn I (bit S :: Γ)).fam γ
  let c := I.inhale (bit S) f
  let d := (RTm.lam (RTm.case (.var .z) (r.wk (A := bit S)).wk (s.wk (A := bit S)).wk)).den γ
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d := RTm.funSupports_den _ _
  have hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c := supports_inhale _ _
  have he := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have ex : ∀ b, I.M.Exits c w ∅ b w := fun b => (coin_exits hW γ w w ∅ b).mpr ⟨rfl, rfl⟩
  have pick : ∀ p : I.T (I.lab l) → Prop, (∃ b, p (d b)) ↔ p (r.den γ) ∨ p (s.den γ) := by
    intro p
    have hb : ∀ b, d b = Sum.elim (fun _ => r.den γ) (fun _ => s.den γ) b := branch r s γ
    constructor
    · rintro ⟨b, h⟩
      rw [hb] at h
      cases b <;> [exact Or.inl h; exact Or.inr h]
    · rintro (h | h)
      · exact ⟨Sum.inl PUnit.unit, by rw [hb]; exact h⟩
      · exact ⟨Sum.inr PUnit.unit, by rw [hb]; exact h⟩
  have dis := Finset.disjoint_empty_left (supp (𝔸 := 𝔸) γ)
  change (I.M.Faults (Tree.bind c d) w ↔ _) ∧ (∀ o, I.M.ExitsTo (Tree.bind c d) w o ↔ _) ∧
    (I.M.Diverges (Tree.bind c d) w ↔ _)
  refine ⟨?_, fun o => ?_, ?_⟩
  · rw [← pick (fun t => I.M.Faults t w)]
    constructor
    · intro h
      rcases Machine.Halts.of_bind he he.fault hc h ∅ with hf | ⟨B, b, _, h₁, _, h₂⟩
      · exact (Option.some_ne_none _ ((Machine.faults_op_iff (M := I.M) (a := inhA _ (bit S) f)).mp hf)).elim
      · obtain ⟨_, rfl⟩ := (coin_exits hW γ _ _ B b).mp h₁
        exact ⟨b, h₂⟩
    · rintro ⟨b, h⟩
      exact Machine.Halts.bind_right hd (ex b) dis h
  · rw [← pick (fun t => I.M.ExitsTo t w o)]
    constructor
    · rintro ⟨_, _, _, h, rfl⟩
      obtain ⟨B, b, _, C, y, v, h₁, h₂, _, eq⟩ := h.of_bind he hc ∅
      obtain ⟨rfl, rfl⟩ := (coin_exits hW γ _ _ B b).mp h₁
      rw [Finset.empty_union] at eq
      exact ⟨b, C, y, v, h₂, eq⟩
    · rintro ⟨b, B, y, v, h, rfl⟩
      exact ⟨_, _, _, (ex b).bind hd dis h, by rw [Finset.empty_union]⟩
  · rw [← pick (fun t => I.M.Diverges t w)]
    constructor
    · intro h
      rcases h.of_bind he hc ∅ with hf | ⟨B, b, _, h₁, _, h₂⟩
      · exact (Machine.not_diverges_op hf).elim
      · obtain ⟨_, rfl⟩ := (coin_exits hW γ _ _ B b).mp h₁
        exact ⟨b, h₂⟩
    · rintro ⟨b, h⟩
      exact Machine.Diverges.bind_right hd (ex b) dis h

/-- The implementation is on the left. The test detects exactly safety
and inclusion of outcomes, including divergence, on every framed input. -/
theorem choice_iff {r s : RTm I Γ l .reg} {L : LTyR I Γ l} {P : Assn I Γ} :
    EqReg L (RTm.choice r s) s P ↔ TypReg L r P ∧ TypReg L s P ∧
      ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w →
        (∀ o, I.M.ExitsTo (r.den γ) w o → I.M.ExitsTo (s.den γ) w o) ∧
        (I.M.Diverges (r.den γ) w → I.M.Diverges (s.den γ) w) := by
  constructor
  · rintro ⟨tc, ts, eq⟩
    refine ⟨?_, ts.typ, ?_⟩
    · intro γ h hh g w j
      obtain ⟨nc, ex⟩ := tc.typ γ h hh g w j
      obtain ⟨nf, hx, _⟩ := choice_runs hE hW r s γ w
      refine ⟨fun f => nc (nf.mpr (.inl f)), fun B x v hr => ?_⟩
      obtain ⟨C, y, u, ht, e⟩ := (hx (Res.mk B (x, v))).mpr (.inl ⟨B, x, v, hr, rfl⟩)
      rw [e]
      exact ex _ _ _ ht
    · intro γ h hh g w j
      obtain ⟨_, hx, hd⟩ := choice_runs hE hW r s γ w
      obtain ⟨ex, div⟩ := (Machine.out_eq_iff.mp (eq γ h hh g w j)).2 (tc.typ γ h hh g w j).1
      exact ⟨fun o ho => (ex o).mp ((hx o).mpr (.inl ho)), fun hv => div.mp (hd.mpr (.inl hv))⟩
  · rintro ⟨tr, ts, incl⟩
    have eq : AgreeReg (RTm.choice r s) s P := by
      intro γ h hh g w j
      obtain ⟨nf, hx, hd⟩ := choice_runs hE hW r s γ w
      obtain ⟨ex, div⟩ := incl γ h hh g w j
      apply Machine.out_eq_iff.mpr
      exact ⟨nf.trans (or_iff_right (tr γ h hh g w j).1), fun _ =>
        ⟨fun o => (hx o).trans ⟨fun ho => ho.elim (ex o) id, Or.inr⟩,
          hd.trans ⟨fun hv => hv.elim div id, Or.inr⟩⟩⟩
    exact ⟨validReg_none_iff.mpr (fun γ => (ts γ).of_agree (eq γ).symm),
      validReg_none_iff.mpr ts, eq⟩

end SSA.RuleCorrespondence.Proofs
