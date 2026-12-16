module

public import Silmaril.SSA.AddressSimulation.Defs
public import Silmaril.SSA.ResourceLaws.Refill.Thms

/-! Semantic status of the remaining local proof obligation in the
loop-reset derivation for Neel Krishnaswami's theory §5.5. -/

public section

namespace SSA.AddressSimulation.Proofs

open ResetSimulation Ref Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} (P Q : Assn I (A :: Γ))
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include he hi h1 h2 hq in
/-- The local absorption equation required by the syntactic simulation
is valid for every precise footprint, including both framed triples. -/
theorem absorption_valid :
    EqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q) := by
  have h : ValidReg .part (((rest P).wk (A := A)).wk (A := .unit))
      (.app .stoup (.var (.s .z))) (P.wk.and (Assn.eqTop .unit)) Fx.none := by
    refine (ValidReg.app (ValidLab.stoup _ _) (.var (.s .z))).conseq ?_
    rintro ⟨⟨γ, x⟩, u⟩ w ⟨hx, _⟩
    change w ∈ P.sat (γ, x) at hx
    simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hx
  have k := ValidReg.exhale he hi h1 (F := P) .unit hq h
  have t : ValidLab .part (rest P) (remove Q .stoup) (inv P Q) := by
    refine ValidLab.lam ((k.subEffect (Fx.le_none _)).conseq ?_)
    exact fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩
  refine ⟨valid_hv he hi h1 h2 hq t, t, ?_⟩
  rintro γ x u ⟨p, q, _, hq', j⟩ g w l
  obtain ⟨f, _, jf⟩ := join_assoc (join_comm j) l
  have room : Q.Room (Q.wk (A := .unit)) := fun _ z hz _ v a => ⟨.unit, z, hz, v, a⟩
  have hr : Supports (↑(supp (𝔸 := N) x) : Set N) (Tree.ret x : I.T (I.ty A)) :=
    fun π h => by rw [Tree.smul_ret, smul_eq_of_fixes_supp h]
  have e := ResourceLaws.discard_refill he hi h1 h2 (γ, x) hq hq (fun _ _ hx => hx) room hr q hq' f w jf
  have er : (remove Q .stoup).den γ x =
      (I.exhale .unit (Q.wk.fam (γ, x))).bind (fun _ => Tree.ret x) := by
    simp only [remove, RTm.den]
    congr 1
    funext y
    rw [RTm.den_wk]
    exact congrFun (RTm.den_lam_eta (.stoup : RTm I Γ (.arr A) (.lab (.arr A))) γ) x
  have hv' : (hv Q (remove Q .stoup)).den γ x =
      (I.havocT (Q.wk.fam (γ, x))).bind (fun _ => (remove Q .stoup).den γ x) := by
    unfold hv
    change (RTm.havoc Q _).den (γ, x) = _
    rw [RTm.den_havoc]
    congr 1
    funext _
    exact congrFun (RTm.den_lam_eta (remove Q .stoup) γ) x
  rw [hv', er, Model.havocT, Tree.bind_assoc]
  exact e

end SSA.AddressSimulation.Proofs
