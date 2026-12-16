module

public import Silmaril.SSA.SpawnLaws.Residual.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Sequence

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {a : I.T (X × I.Th)} {b : I.T (Y × I.Th)}
  {P F : Set W} {Q : Set (X × W)} {U : Set (Y × W)}

private noncomputable def together (p : (X × I.Th) × (Y × I.Th)) : I.T (X × Y) :=
  (I.sch.inter p.1.2.1 p.2.2.1).bind fun _ => Tree.ret (p.1.1, p.2.1)

private def last (x : X) (q : Y × I.Th) : I.T (X × Y) :=
  q.2.1.bind fun _ => Tree.ret (x, q.1)

private theorem together_perm (π : FinPerm 𝔸) (p : (X × I.Th) × (Y × I.Th)) :
    π • together p = together (π • p) := by
  unfold together
  simp only [Tree.smul_bind, Tree.smul_ret, I.sch.smul_inter]
  rfl

private theorem last_perm (π : FinPerm 𝔸) (x : X) (p : Y × I.Th) :
    π • last x p = last (π • x) (π • p) := by
  simp only [last, Tree.smul_bind, Tree.smul_ret]
  rfl

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
private theorem close_pairTh (p : (X × I.Th) × (Y × I.Th)) :
    Sched.close (I.sch.pairTh p) = together p := by
  obtain ⟨_, hs⟩ := I.sch.finSupp_join2 p.1.2.2 p.2.2.2
  simp only [Sched.close, Sched.pairTh, Tree.ret_bind, Tree.fs_val hs]
  simp only [Sched.join2, Tree.bind_assoc, Tree.ret_bind, together]

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I)

include hE hI hW progress

-- The first residual and the second main thread can be run in either
-- order. Both must be local. The second residual can then run last.
private theorem resume_before (tb : I.M.Thread I.TAct b F (residualPost I U))
    (lb : Acts (LocalChoice I) b) (p : X × I.Th) {v : W}
    (dr : Drains I p.2 v) (loc : Acts (LocalChoice I) p.2.1) :
    I.M.Agree (b.bind fun q => together (p, q))
      (p.2.1.bind fun _ => b.bind (last p.1)) (star F {v}) := by
  have tv := child_thread loc dr
  have sf : Supports (↑(supp (𝔸 := 𝔸) v) : Set 𝔸) ({v} : Set W) :=
    supports_set fun π hπ _ e => by cases e; exact smul_eq_of_fixes_supp hπ
  have sl : FunSupports (↑(supp (𝔸 := 𝔸) p.1) : Set 𝔸)
      (fun q : (Y × I.Th) × PUnit => last p.1 q.1) := by
    intro π hπ q
    change π • last p.1 q.1 = _
    rw [last_perm, smul_eq_of_fixes_supp hπ]
    rfl
  have left := inter_first_left hE hI hW progress tb tv lb sl
  have right := inter_first_right hE hI hW progress tb tv loc sl
  refine Agree.trans ?_ (left.symm.trans right)
  have sk : FunSupports (↑(supp (𝔸 := 𝔸) p) : Set 𝔸)
      (fun q : Y × I.Th => together (p, q)) := by
    intro π hπ q
    change π • together (p, q) = _
    rw [together_perm, Prod.smul_mk, smul_eq_of_fixes_supp hπ]
  have sk' : FunSupports (↑(supp (𝔸 := 𝔸) p) : Set 𝔸)
      (fun q : Y × I.Th => p.2.1.bind fun _ => last p.1 q) := by
    intro π hπ q
    change π • (p.2.1.bind fun _ => last p.1 q) = _
    simp only [Tree.smul_bind, last_perm]
    change (π • p).2.1.bind (fun _ => last (π • p).1 (π • q)) = _
    rw [smul_eq_of_fixes_supp hπ]
  obtain ⟨_, sb⟩ := tb.sup
  obtain ⟨_, su⟩ := tb.supQ
  have sf' := supports_starPost su sf
  rw [← Finset.coe_union] at sf'
  refine Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    sb sb sk sk' sf' (Triple.frame su sf tb.triple) (Agree.refl _ _) ?_
  rintro q w ⟨k, _, ⟨m, r, j, _, d, loc'⟩, rfl, j'⟩ g z jz
  obtain ⟨rv, jrv, jm⟩ := join_assoc j j'
  obtain ⟨mg, _, jf⟩ := join_assoc (join_comm jm) jz
  have l := loc' 1
  rw [one_smul] at l
  have sr : FunSupports (↑(supp (𝔸 := 𝔸) (p.1, q.1)) : Set 𝔸)
      (fun _ : PUnit × PUnit => (Tree.ret (p.1, q.1) : I.T _)) :=
    fun π hπ _ => (Tree.smul_ret π _).trans (congrArg Tree.ret (smul_eq_of_fixes_supp hπ))
  exact inter_first_left hE hI hW progress tv (child_thread l d) loc sr rv
    ⟨_, r, rfl, rfl, join_comm jrv⟩ mg z jf

theorem agree_close_join (ta : I.M.Thread I.TAct a P (residualPost I Q))
    (tb : I.M.Thread I.TAct b F (residualPost I U))
    (la : Acts (LocalChoice I) a) (lb : Acts (LocalChoice I) b)
    {D : Finset 𝔸} (sf : Supports (↑D : Set 𝔸) F) :
    I.M.Agree (Sched.close (I.sch.joinP a b))
      ((Sched.close a).bind fun x => (Sched.close b).bind fun y => Tree.ret (x, y)) (star P F) := by
  have sk : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (together (I := I) (X := X) (Y := Y)) :=
    fun π _ p => together_perm π p
  have eq : Sched.close (I.sch.joinP a b) = (I.sch.inter a b).bind together := by
    rw [Sched.close, Sched.joinP, Tree.bind_assoc]
    congr 1
    exact funext close_pairTh
  rw [eq]
  refine (inter_first_left hE hI hW progress ta tb la sk).trans ?_
  obtain ⟨_, sa⟩ := ta.sup
  obtain ⟨s, sb⟩ := tb.sup
  obtain ⟨_, sq⟩ := ta.supQ
  have k₁ : FunSupports (↑s : Set 𝔸) (fun p : X × I.Th => b.bind fun q => together (p, q)) := by
    intro π hπ p
    change π • (b.bind fun q => together (p, q)) = _
    simp only [Tree.smul_bind, sb π hπ, together_perm, Prod.smul_mk, smul_inv_smul]
  have k₂ : FunSupports (↑s : Set 𝔸) (fun p : X × I.Th => p.2.1.bind fun _ => b.bind (last p.1)) := by
    intro π hπ p
    change π • (p.2.1.bind fun _ => b.bind (last p.1)) = _
    simp only [Tree.smul_bind, sb π hπ, last_perm, smul_inv_smul]
    rfl
  have sq' := supports_starPost sq sf
  rw [← Finset.coe_union] at sq'
  simp only [Sched.close, Tree.bind_assoc, Tree.ret_bind]
  refine Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    sa sa k₁ k₂ sq' (Triple.frame sq sf ta.triple) (Agree.refl _ _) ?_
  rintro p w ⟨k, f, ⟨m, r, j, _, dr, loc⟩, hf, j'⟩ g z jz
  obtain ⟨rf, jrf, jm⟩ := join_assoc j j'
  obtain ⟨mg, _, jf⟩ := join_assoc (join_comm jm) jz
  have l := loc 1
  rw [one_smul] at l
  exact resume_before hE hI hW progress tb lb p dr l rf ⟨f, r, hf, rfl, join_comm jrf⟩ mg z jf

end Silmaril.SSA.SpawnLaws.Proofs
