module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# Base equations on records and under a change of stoup

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md`
§§4.9, 4.11 and theory §1.9. See `NOTICES/KrishnaswamiSSA`.
The semantic statements permit partial terms and arbitrary grades.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l j : S.LTy} {K : LTyR I Γ k} {L : LTyR I Γ l}
  {u v : RTm I Γ l (.lab k)}

private theorem eq_entries :
    EqLab L u v K ↔ ∀ γ x w, w ∈ K.at γ x →
      I.M.Triple (u.den γ x) {w} (L.post γ) ∧ I.M.Agree (u.den γ x) (v.den γ x) {w} := by
  constructor
  · rintro ⟨ht, _, eq⟩ γ x w hw
    constructor
    · rintro z rfl
      exact validLab_none_iff.mp ht γ x z hw
    · rintro z rfl
      exact eq γ x z hw
  · intro h
    have ht : TypLab L u K := fun γ x w hw => (h γ x w hw).1 w rfl
    have eq : AgreeLab u v K := fun γ x w hw => (h γ x w hw).2 w rfl
    exact ⟨validLab_none_iff.mpr ht, validLab_none_iff.mpr
      (fun γ x => (ht γ x).of_agree (eq γ x)), eq⟩

/-- A meet takes a union of the entry domains, including for nested records. -/
theorem label_meet_iff {M : LTyR I Γ k} :
    EqLab L u v (K.meet M) ↔ EqLab L u v K ∧ EqLab L u v M := by
  simp only [eq_entries, LTyR.at_meet, Set.mem_union]
  exact ⟨fun h => ⟨fun γ x w hw => h γ x w (.inl hw), fun γ x w hw => h γ x w (.inr hw)⟩,
    fun ⟨a, b⟩ γ x w h => h.elim (a γ x w) (b γ x w)⟩

/-- Equality under an existential entry is equality after weakening the
terms, with the witness visible in the refined entry type. -/
theorem label_ex_iff {A : S.Ty} {M : LTyR I (A :: Γ) k} :
    EqLab L u v M.ex ↔ EqLab L.wk u.wk v.wk M := by
  rw [eq_entries, eq_entries]
  constructor
  · intro h ⟨γ, a⟩ x w hw
    rw [RTm.den_wk, RTm.den_wk, LTyR.post_wk]
    exact h γ x w (by rw [LTyR.at_ex]; exact ⟨a, hw⟩)
  · intro h γ x w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨a, ha⟩ := hw
    have hx := h (γ, a) x w ha
    rwa [RTm.den_wk, RTm.den_wk, LTyR.post_wk] at hx

variable {P : Assn I Γ} {M : LTyR I Γ j} {r s : RTm I Γ k .reg} {a b : RTm I Γ k (.lab j)}
  {η : RTm I Γ k (.lab k)} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W)

include he hi hw

/-- Semantic up-to introduction. The continuation can change the stoup type. -/
theorem region_intro (hu : TypLab L u K) (eq : EqReg K r s P) :
    EqReg L (r.ssubst u) (s.ssubst u) P := by
  have h := validLab_none_iff.mpr hu
  have h₁ := ValidReg.slet he hi hw h ((validReg_none_set_iff Fx.none).mpr eq.1)
  have h₂ := ValidReg.slet he hi hw h ((validReg_none_set_iff Fx.none).mpr eq.2.1)
  have ha := AgreeReg.slet he hi hw (t := u) (t' := u) eq.1.typ
    (fun _ _ _ _ _ _ _ => rfl) eq.2.2
  exact ⟨fun γ => by rw [RTm.den_ssubst]; exact h₁ γ,
    fun γ => by rw [RTm.den_ssubst]; exact h₂ γ,
    fun γ => by rw [RTm.den_ssubst, RTm.den_ssubst]; exact ha γ⟩

/-- Up-to introduction at all entries of a label. -/
theorem label_intro (hu : TypLab L u K) (eq : EqLab K a b M) :
    EqLab L (a.ssubst u) (b.ssubst u) M := by
  have h := validLab_none_iff.mpr hu
  have h₁ := ValidLab.slet he hi hw h ((validLab_none_set_iff Fx.none).mpr eq.1)
  have h₂ := ValidLab.slet he hi hw h ((validLab_none_set_iff Fx.none).mpr eq.2.1)
  have ha := AgreeLab.slet he hi hw (t := u) (t' := u) (validLab_none_iff.mp eq.1)
    (fun _ _ _ _ _ _ _ => rfl) eq.2.2
  exact ⟨fun γ x => by rw [RTm.den_ssubst]; exact h₁ γ x,
    fun γ x => by rw [RTm.den_ssubst]; exact h₂ γ x,
    fun γ x => by rw [RTm.den_ssubst, RTm.den_ssubst]; exact ha γ x⟩

/-- Up-to elimination when the actual continuation absorbs the reset.
No syntactic stoup-substitution lemma is assumed. -/
theorem region_use (hr : TypReg K r P) (hs : TypReg K s P)
    (eq : EqReg K (r.ssubst η) (s.ssubst η) P) (ignores : EqLab L u (η.ssubst u) K) :
    EqReg L (.slet u r) (.slet u s) P := by
  have ht := ignores.1
  have left := AgreeReg.slet he hi hw (r' := r) hr ignores.2.2 (fun _ _ _ _ _ _ => rfl)
  have right := AgreeReg.slet he hi hw (r' := s) hs ignores.2.2 (fun _ _ _ _ _ _ => rfl)
  have mid := (region_intro he hi hw (validLab_none_iff.mp ht) eq).2.2
  refine ⟨ValidReg.slet he hi hw ht ((validReg_none_set_iff Fx.none).mpr (validReg_none_iff.mpr hr)),
    ValidReg.slet he hi hw ht ((validReg_none_set_iff Fx.none).mpr (validReg_none_iff.mpr hs)), ?_⟩
  intro γ w h g z jn
  refine (left γ w h g z jn).trans (Eq.trans ?_ (right γ w h g z jn).symm)
  simpa only [RTm.den_ssubst, RTm.den, Tree.bind_assoc] using mid γ w h g z jn

/-- Up-to elimination for the label judgement with the same entry record. -/
theorem label_use (ha : TypLab K a M) (hb : TypLab K b M)
    (eq : EqLab K (a.ssubst η) (b.ssubst η) M) (ignores : EqLab L u (η.ssubst u) K) :
    EqLab L (.slet u a) (.slet u b) M := by
  have ht := ignores.1
  have left := AgreeLab.slet he hi hw (s' := a) ha ignores.2.2 (fun _ _ _ _ _ _ _ => rfl)
  have right := AgreeLab.slet he hi hw (s' := b) hb ignores.2.2 (fun _ _ _ _ _ _ _ => rfl)
  have mid := (label_intro he hi hw (validLab_none_iff.mp ht) eq).2.2
  refine ⟨ValidLab.slet he hi hw ht ((validLab_none_set_iff Fx.none).mpr (validLab_none_iff.mpr ha)),
    ValidLab.slet he hi hw ht ((validLab_none_set_iff Fx.none).mpr (validLab_none_iff.mpr hb)), ?_⟩
  intro γ x w h g z jn
  refine (left γ x w h g z jn).trans (Eq.trans ?_ (right γ x w h g z jn).symm)
  simpa only [RTm.den_ssubst, RTm.den, Tree.bind_assoc] using mid γ x w h g z jn

/-- Simulation with a variant on the first body. The other loop and the
change of entry need only partial typings. Neither determinism nor
nonblocking nor transitivity of the variant relation is required. -/
theorem variant_sim {O : S.Ty} {j' : S.LTy} {N : LTyR I (O :: Γ) j} {N' : LTyR I Γ j'}
    {t : RTm I Γ (.prod k j) (.lab j)} {t' : RTm I Γ (.prod k j') (.lab j')}
    {h : RTm I Γ j' (.lab j)}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (smaller : TypLab (.prod K.wk (N.lower ρ hρ)) t.wk N)
    (hs : TypLab L u K) (ht : TypLab (.prod K N') t' N') (hh : TypLab N' h N.ex)
    (square : EqLab (.prod K N') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') N.ex) :
    EqLab L (.fix u t) (h.ssubst (.fix u t')) N.ex := by
  let loop := RTm.fix u t'
  let result := h.ssubst loop
  have tl : ValidLab .part L loop (N'.set Fx.none) :=
    ValidLab.fix he hi hw (validLab_none_iff.mpr hs)
      ((validLab_none_set_iff Fx.none).mpr (validLab_none_iff.mpr ht))
  have tp : TypLab L (.pair u loop) (.prod K N') :=
    validLab_none_iff.mp (ValidLab.pair (validLab_none_iff.mpr hs) tl)
  have tr : TypLab L result N.ex := by
    have hv := ValidLab.slet he hi hw tl ((validLab_none_set_iff Fx.none).mpr (validLab_none_iff.mpr hh))
    intro γ x
    rw [show result = h.ssubst loop from rfl, RTm.den_ssubst]
    exact validLab_none_iff.mp hv γ x
  have sq := (label_intro he hi hw tp square).2.2
  have sol : AgreeLab result (t.ssubst (.pair u result)) N.ex := by
    intro γ x
    have e := (sq γ x).symm
    have back := RTm.den_fix_beta u t' γ
    change loop.den γ = _ at back
    rw [RTm.den_ssubst] at back
    have left : ((h.ssubst t').ssubst (.pair u loop)).den γ x = result.den γ x := by
      simp only [result, RTm.den_ssubst, RTm.den, Tree.bind_assoc]
      congr 1
      exact back.symm
    rw [left] at e
    convert e using 1
    simp only [result, RTm.den_ssubst, RTm.den, Tree.bind_assoc]
    congr 1
    funext y
    cases y with
    | inl => simp only [Tree.ret_bind]
    | inr => simp only [Tree.bind_assoc, Tree.ret_bind]
  have eq := AgreeLab.fixUnique he hi hw ρ hρ wf smaller sol
  exact ⟨validLab_none_iff.mpr (fun γ x => (tr γ x).of_agree (eq γ x)),
    validLab_none_iff.mpr tr, fun γ x => (eq γ x).symm⟩

end SSA.RuleCorrespondence.Proofs
