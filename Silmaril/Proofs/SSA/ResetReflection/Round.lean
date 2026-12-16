module

public import Silmaril.SSA.FixIgnores.Thms
import Silmaril.Proofs.SSA.ResetReflection.Entry

/-! Typing reflection through Neel Krishnaswami's precise reset. -/

public section

namespace SSA.ResetReflection.Proofs

open Nom SepAlg Ref Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W) (hq : Precise Q)
  {γ : I.env Γ} {x z : I.ty A} {w v g : W} {B : Finset 𝔸}

variable {l k : S.LTy} {K : LTyR I Γ k} {L : LTyR I Γ l}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

private theorem inject : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
    (fun a : I.ty A => (Tree.ret (Sum.inr a) : I.T (I.lab k ⊕ I.ty A))) :=
  fun π _ _ => Tree.smul_ret π _

private theorem supported (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Machine.hat (Y := I.lab k) ((entry Q).den γ)) := by
  rintro π hp (y | a)
  · exact Tree.smul_ret π _
  have b := ((entry Q).funSupports_den γ).bind (inject (k := k))
  rw [Finset.coe_empty, Set.union_empty] at b
  exact b π hp a

include he hi h1 h2 hq

theorem reflect_triple {c : I.T (I.lab k ⊕ I.ty A)} {U : Set W}
    (hc : I.M.Triple (c.bind (Machine.hat ((entry Q).den γ))) U ((LTyR.prod K (inv P Q)).post γ)) :
    I.M.Triple c U ((LTyR.prod K (inv P Q)).post γ) := by
  have e := Machine.withGhost_equivariant (El := TyDen I.base) he
  have hd := supported (Q := Q) (k := k) γ
  have post := (LTyR.prod K (inv P Q)).supports_post γ
  intro h hh g w j
  have nf := (hc h hh g w j).1
  refine ⟨Machine.not_faults_of_bind e hd nf, ?_⟩
  intro B y v ex
  let D := supp (𝔸 := 𝔸) g ∪ supp (𝔸 := 𝔸) γ
  obtain ⟨C, z, u, hz, eq, fresh⟩ := ex.exists_rep_disjoint e D
  obtain ⟨fg, fγ⟩ := Finset.disjoint_union_right.mp fresh
  suffices I.M.SimGood ((LTyR.prod K (inv P Q)).post γ) g z u by
    obtain ⟨p, jp, hp⟩ := this
    exact ⟨C, z, p, u, eq, fg, ⟨_, post, fγ⟩, jp, hp⟩
  cases z with
  | inl y =>
    have run := Machine.Exits.bind hd hz fγ (Machine.Exits.ret (Sum.inl y) u)
    rw [Finset.union_empty] at run
    exact hc.exits post hh j run fresh
  | inr a =>
    have n := Machine.not_faults_cont hd nf hz fγ
    have safe := Machine.not_faults_of_bind e (inject (k := k)) n
    obtain ⟨E, v, fe, out⟩ := exit_of_safe he hi h1 h2 hq safe D
    have last := Machine.Exits.bind (inject (k := k)) out (Finset.disjoint_empty_right _)
      (Machine.Exits.ret (Sum.inr a) v)
    rw [Finset.union_empty] at last
    have run := Machine.Exits.bind hd hz fγ last
    have ok := hc.exits post hh j run (Finset.disjoint_union_left.mpr ⟨fresh, fe⟩)
    exact (frame_iff (P := P) h1 hq out).mpr ok

theorem round_iff :
    TypLab (.prod K (inv P Q)) (onBack Q t) (inv P Q) ↔ TypLab (.prod K (inv P Q)) t (inv P Q) := by
  refine ⟨?_, typ_onBack he hi h1 h2 hq⟩
  intro ht γ x
  have h := ht γ x
  rw [den_onBack] at h
  exact reflect_triple he hi h1 h2 hq h

variable (premise : EqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
include premise

theorem agreement : AgreeLab (.fix s t) (hv Q (.fix s t)) (inv P Q) := by
  have ht := (round_iff he hi h1 h2 hq).mp premise.1.typ
  have hs := (ValidLab.stoup .part K).typ
  have h := fix_ignores he hi h1 h2 hq hs ht premise.2.2
  intro γ x
  let f : RTm I Γ k (.lab (.arr A)) := .fix .stoup t
  have a := Machine.Agree.prefix (Machine.withGhost_equivariant he)
    (Machine.withGhost_noInvent hi h1) ((f.funSupports_den γ).apply x)
    (((hv Q f).funSupports_den γ).apply x) (s.funSupports_den γ) (h.2.2 γ x)
  rw [den_hv, Tree.bind_assoc] at a
  rw [den_hv]
  simpa only [f, RTm.den, Tree.bind_ret] using a

theorem defined_iff : EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) ↔
    TypLab L (.fix s t) (inv P Q) := by
  refine ⟨fun eq => eq.1.typ, fun h => ?_⟩
  have v := validLab_none_iff.mpr h
  exact ⟨v, valid_hv he hi h1 h2 hq v, agreement he hi h1 h2 hq premise⟩

theorem endpoint_iff : TypLab L (.fix s t) (inv P Q) ↔
    TypLab L (hv Q (.fix s t)) (inv P Q) := by
  have eq := agreement (s := s) he hi h1 h2 hq premise
  exact ⟨fun h γ x => (h γ x).of_agree (eq γ x), fun h γ x => (h γ x).of_agree (eq γ x).symm⟩

end SSA.ResetReflection.Proofs
