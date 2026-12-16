module

public import Silmaril.SSA.VectorTypicality.Normalize.Thms
public import Silmaril.SSA.HeapTypicality.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

variable {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' : ℕ} {φ : Fx}

/-- Equal outcome sets on the bare heap transport any equivariant
exit post, even when the two runs did not allocate the same names. -/
private theorem transport (hr : Block A d n r) (hp : Named P) (ok : LocalPost n r P U)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    LocalPost n' s P U := by
  intro γ w hw
  have ht := (local_iff_typ (φ := .one) hr hp).mp ok γ
  obtain ⟨hf, ho⟩ := Machine.out_eq_iff.mp (ha γ w hw)
  have hn := (ok γ w hw).1
  refine ⟨mt hf.mpr hn, fun B a u hx hd _ => ?_⟩
  obtain ⟨_, _, _, he, eq⟩ := ((ho hn).1 (Res.mk B (a, u))).mpr ⟨_, _, _, hx, rfl⟩
  obtain ⟨C, b, v, hv, eq', hc⟩ := he.exists_rep_disjoint (Machine.withGhost_equivariant equivariant) (supp γ)
  obtain ⟨q, j, hu⟩ := ht.exits ((LTyR.arr A U .one).supports_post γ) hw (join_emp w) hv
    (by rwa [NomSepAlg.supp_emp, Finset.empty_union])
  rw [← join_func j (join_emp q)] at hu
  obtain ⟨π, e, hfix, _⟩ := Res.exists_perm_of_mk_eq (eq.trans eq').symm (supp γ) hc hd
  have h := U.smul_mem π (γ, b) v hu
  change π • v ∈ U.sat (π • γ, π • b) at h
  have hb : π • b = a := congrArg Prod.fst e
  have hv' : π • v = u := congrArg Prod.snd e
  rwa [smul_eq_of_fixes_supp hfix, hb, hv'] at h

/-- Normalize both blocks to the same vector specification, with the
arity justified by the left-hand program alone. -/
theorem Proofs.common_form {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' k : ℕ}
    (hr : Block A d n r) (hs : Block A d' n' s) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : Live k n r P)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) (φ : Fx) :
    ∃ Q : Post N Γ A, Q.Functional ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P) ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) s (spec k P Q) P) := by
  obtain ⟨Q, hq, hv, hu⟩ := graph hr hp ok hb
  have h : (Q.hidden k).Entails U := fun _ _ ⟨ys, _, he⟩ => (hu _ ys _ _ he).2.1
  exact ⟨Q, hq, normalize_to hr hp hq hv h φ, normalize_to hs hp hq (transport hr hp.named hv ha) h φ⟩

private theorem ren_block (hr : Block A d n r) {Δ : Ctx sig} (ρ : Ren Γ Δ) :
    Block A d n (r.ren ρ) := by
  induction hr generalizing Δ with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih ih' => exact .case _ (ih _) (ih' _)
  | op f _ hf _ ih => exact .op f _ hf (ih _)

/-- C2 on named, hence uniformly bounded, owned heaps. Only the left
post and equality of unframed outcomes are needed. No constraint on
the number of surviving names on either side. -/
theorem Proofs.complete {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' : ℕ} {φ : Fx}
    (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P) (ok : LocalPost n r P U)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) := by
  obtain ⟨B, R, he, rfl⟩ := hp
  let V := U.map (fun δ : (model N).env (A :: B :: Γ) => (δ.1.1, δ.2)) fun _ _ => rfl
  have hv : LocalPost n r.wk R V := by
    rintro ⟨γ, b⟩ w hw
    rw [RTm.den_wk]
    obtain ⟨hf, hh⟩ := ok γ w ⟨b, hw⟩
    exact ⟨hf, fun C a u hx hd hc => hh C a u hx
      (hd.mono_right (by rw [supp_cons]; exact Finset.subset_union_left)) hc⟩
  have hag : ∀ δ w, w ∈ R.sat δ → (model N).M.out (r.wk.den δ) w = (model N).M.out (s.wk.den δ) w := by
    rintro ⟨γ, b⟩ w hw
    rw [RTm.den_wk, RTm.den_wk]
    exact ha γ w ⟨b, hw⟩
  obtain ⟨_, _, ht, ht'⟩ := Proofs.common_form (ren_block hr Ren.wk) (ren_block hs Ren.wk)
    he hv (live_of_le (le_refl n)) hag φ
  exact .exEq (.transReg ht (.symmReg ht'))

end SSA.VectorTypicality
