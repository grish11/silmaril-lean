module

public import Silmaril.SSA.SpawnLaws.Residual.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Drain

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {c : I.T X} {d : I.T Y}
  {P P' : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} {s : Finset 𝔸}

theorem child_thread {v : W} {r : I.Th} (l : Acts (LocalChoice I) r.1) (h : Drains I r v) :
    I.M.Thread I.TAct r.1 {v} (thPost 𝔸 W ∅) :=
  ⟨l.mono (fun _ a => a.imp_left GAct.loc), drains_iff.mp h, r.2, ⟨_, empty_support⟩⟩

private theorem ordered_sup {s t : Finset 𝔸} (hc : Supports (↑s : Set 𝔸) c)
    (hd : Supports (↑t : Set 𝔸) d) (pair : X → Y → Z)
    (hp : ∀ (π : FinPerm 𝔸) x y, π • pair x y = pair (π • x) (π • y)) :
    Supports (↑(s ∪ t) : Set 𝔸) (c.bind fun x => d.bind fun y => Tree.ret (pair x y)) := by
  intro π hπ
  rw [Tree.smul_bind, (supports_mono Finset.subset_union_left hc) π hπ]
  congr 1
  funext x
  rw [Tree.smul_bind, (supports_mono Finset.subset_union_right hd) π hπ]
  congr 1
  funext y
  rw [Tree.smul_ret, hp, smul_inv_smul, smul_inv_smul]

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I)

include hE hI hW progress

theorem inter_first_left (hc : I.M.Thread I.TAct c P Q) (hd : I.M.Thread I.TAct d P' Q')
    (loc : Acts (LocalChoice I) c) {k : X × Y → I.T Z} (sk : FunSupports (↑s : Set 𝔸) k) :
    I.M.Agree ((I.sch.inter c d).bind k) (c.bind fun x => d.bind fun y => k (x, y)) (star P P') := by
  obtain ⟨_, sc⟩ := hc.sup
  obtain ⟨_, sd⟩ := hd.sup
  have h := I.sch.agree_inter_seq_left_ghost hE hI hW progress loc hd.acts hc.triple hd.triple sc sd
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have t := Thread.inter I.sch e hW (I.tAct_persAct hW) (.inr rfl) hc hd
  obtain ⟨_, si⟩ := t.sup
  obtain ⟨_, sq⟩ := t.supQ
  have hh := Agree.bind e (Machine.withGhost_noInvent hI hW) si
    (ordered_sup sc sd Prod.mk (fun _ _ _ => rfl)) sk sk sq t.triple h (fun _ => Agree.refl _ _)
  simpa only [Tree.bind_assoc, Tree.ret_bind] using hh

theorem inter_first_right (hc : I.M.Thread I.TAct c P Q) (hd : I.M.Thread I.TAct d P' Q')
    (loc : Acts (LocalChoice I) d) {k : X × Y → I.T Z} (sk : FunSupports (↑s : Set 𝔸) k) :
    I.M.Agree ((I.sch.inter c d).bind k) (d.bind fun y => c.bind fun x => k (x, y)) (star P P') := by
  obtain ⟨_, sc⟩ := hc.sup
  obtain ⟨_, sd⟩ := hd.sup
  have h := I.sch.agree_inter_seq_ghost hE hI hW progress hc.acts loc hc.triple hd.triple sc sd
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have t := Thread.inter I.sch e hW (I.tAct_persAct hW) (.inr rfl) hc hd
  obtain ⟨_, si⟩ := t.sup
  obtain ⟨_, sq⟩ := t.supQ
  have hh := Agree.bind e (Machine.withGhost_noInvent hI hW) si
    (ordered_sup sd sc (fun y x => (x, y)) (fun _ _ _ => rfl)) sk sk sq t.triple h
    (fun _ => Agree.refl _ _)
  simpa only [Tree.bind_assoc, Tree.ret_bind] using hh

theorem agree_close_seq {a : I.T (X × I.Th)} {b : X → I.T (Y × I.Th)}
    (ta : I.M.Thread I.TAct a P (residualPost I Q))
    (tb : ∀ x, I.M.Thread I.TAct (Sched.close (b x)) {h | (x, h) ∈ Q} Q')
    (sb : FunSupports (↑s : Set 𝔸) b) :
    I.M.Agree (Sched.close (I.sch.seqS a b)) ((Sched.close a).bind fun x => Sched.close (b x)) P := by
  rw [close_seq, Sched.close, Tree.bind_assoc]
  simp only [Tree.bind_assoc, Tree.ret_bind]
  have sk : FunSupports (↑s : Set 𝔸) (fun p : X × I.Th =>
      (I.sch.inter p.2.1 (Sched.close (b p.1))).bind fun r => Tree.ret r.2) := by
    intro π hπ p
    change π • ((I.sch.inter p.2.1 (Sched.close (b p.1))).bind fun r => Tree.ret r.2) = _
    rw [Tree.smul_bind, I.sch.smul_inter, Sched.smul_close, sb π hπ]
    congr 1
    funext y
    rw [Tree.smul_ret]
    exact congrArg Tree.ret (smul_inv_smul π y.2)
  have sk' : FunSupports (↑s : Set 𝔸) (fun p : X × I.Th =>
      p.2.1.bind fun _ => Sched.close (b p.1)) := by
    intro π hπ p
    change π • (p.2.1.bind fun _ => Sched.close (b p.1)) = _
    rw [Tree.smul_bind]
    congr 1
    funext u
    rw [Sched.smul_close, sb π hπ]
    rfl
  obtain ⟨_, sa⟩ := ta.sup
  obtain ⟨_, sq⟩ := ta.supQ
  refine Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW)
    sa sa sk sk' sq ta.triple (Agree.refl _ _) ?_
  rintro ⟨x, t⟩ w ⟨m, r, j, q, dr, loc⟩
  have l := loc 1
  rw [one_smul] at l
  have sr : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun p : PUnit × Y => (Tree.ret p.2 : I.T _)) := fun π _ p => Tree.smul_ret π p.2
  have h := inter_first_left hE hI hW progress (child_thread l dr) (tb x) l sr
  simp only [Tree.bind_ret] at h
  exact h w ⟨r, m, rfl, q, join_comm j⟩

end Silmaril.SSA.SpawnLaws.Proofs
