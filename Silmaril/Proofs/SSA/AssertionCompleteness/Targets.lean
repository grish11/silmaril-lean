module

public import Silmaril.SSA.AssertionCompleteness.Defs
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs
import Silmaril.Proofs.SSA.AssertionCompleteness.Observation
import Silmaril.Proofs.SSA.AssertionCompleteness.Structural

public section

namespace Silmaril.SSA.AssertionCompleteness.Proofs

open _root_.SSA

open Pointers in
theorem pointers_not_typical : ¬ Pointers.language.Typical false := by
  let v : Tm Std.sig .pure [Loc, Loc] Loc := .var .z
  let w : Tm Std.sig .pure [Loc, Loc] Loc := .var (.s .z)
  let test (I : Ref.Model ℕ Std.sig (Heap ℕ)) : Prop :=
    Ref.EqReg (I := I) (.arr Loc .top .none) (.app .stoup v) (.app .stoup w)
      (.eq (Tm.pop (S := Std.sig) .ptr v) (Tm.pop (S := Std.sig) .ptr w))
  have good : test (Std.model ℕ) := by
    apply jumps_iff.mpr
    refine ⟨fun _ _ _ => trivial, fun γ ⟨_, h⟩ => ?_⟩
    change (Std.model ℕ).val (Tm.pop (S := Std.sig) .ptr v) γ =
      (Std.model ℕ).val (Tm.pop (S := Std.sig) .ptr w) γ at h
    rw [Ref.Model.val.eq_2, Ref.Model.val.eq_2] at h
    exact Val.name.inj h
  intro h
  have bad : test collapsed := h () (.app .stoup v) (.app .stoup w) (v, w) good true
  have eq := (jumps_iff.mp bad).2 ((.unit, 0), 1) ⟨SepAlg.emp, by
    change collapsed.val (Tm.pop (S := Std.sig) .ptr v) _ =
      collapsed.val (Tm.pop (S := Std.sig) .ptr w) _
    rw [Ref.Model.val.eq_2, Ref.Model.val.eq_2]⟩
  simp only [v, w, Ref.Model.val, Ref.Model.var] at eq
  exact Nat.one_ne_zero eq

variable {S : Sig} {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Ref.Model N S W} {Γ : Ctx S} {sg : Ref.Specs I} {e : Ref.EffAlg I}

theorem exit_den (γ : I.env Γ) : (realize I Flow.exit.term).den γ = Tree.ret .unit := by
  let c : PUnit → I.T (PUnit ⊕ PUnit) := fun u => Tree.ret (.inl u)
  change Tree.bind (Tree.dagger c .unit) Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_fix]
  simp [c, Tree.ret_bind]

private theorem immediate {l : S.LTy} (L : Ref.LTyR I Γ l) :
    Ref.Der sg e (.eqLab L (.fix .stoup (.fst .stoup)) .stoup L) := by
  have hx : Ref.Der sg e (.lab .part L (.fix .stoup (.fst .stoup)) L) :=
    .fix .stoup (.fst .stoup)
  have hy : Ref.Der sg e (.lab .part L (.fst (.pair .stoup (.fix .stoup (.fst .stoup)))) L) :=
    .fst (.pair .stoup hx)
  exact (hx.fixBeta hy).transLab (.andBeta1 hy .stoup)

theorem flow_complete (a b : Flow) (P : Ref.Assn I Γ)
    (h : Equivalent (realize I a.term) (realize I b.term) P) :
    Ref.Der sg e (.eqReg (.arr .unit .top .none) (realize I a.term) (realize I b.term) P) := by
  let L : Ref.LTyR I Γ (.arr .unit) := .arr .unit .top .one
  let D (a b : Flow) := Ref.Der sg e (.eqReg L (realize I a.term) (realize I b.term) P)
  have ret : D .exit .jump :=
    ((immediate L).congApp (v := .unit) (v' := .unit) (fun _ => rfl)).conseqEq
      (fun _ _ _ => trivial)
  have loop : D .repeat .repeat := by
    have ht : Ref.Der sg e (.lab .part L (.fix .stoup (.snd .stoup)) L) :=
      .fix .stoup (.snd .stoup)
    exact ((ht.app .unit (Fx.one_le (e.fx e.one))).conseq (fun _ _ _ => trivial)).reflReg
  have shape (x : Flow) (γ : I.env Γ) :
      (realize I x.term).den γ = Tree.ret .unit ∨ (realize I x.term).den γ = ⊥ := by
    cases x
    · exact .inl rfl
    · exact .inl (exit_den γ)
    · exact .inr (spin_den γ)
  suffices d : D a b from d.effEq rfl
  by_cases hp : ∃ γ, (P.sat γ).Nonempty
  · obtain ⟨γ, hw⟩ := hp
    have eq := (equivalent_iff P (shape a) (shape b)).mp h γ hw
    have hj : (realize I Flow.jump.term).den γ = Tree.ret .unit := rfl
    have hr : (realize I Flow.repeat.term).den γ = ⊥ := spin_den γ
    cases a <;> cases b
    · exact ret.symmReg.transReg ret
    · exact ret.symmReg
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.symm.trans hj))).elim
    · exact ret
    · exact ret.transReg ret.symmReg
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.symm.trans (exit_den γ)))).elim
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.trans hj))).elim
    · exact (Tree.bot_ne_ret _ (hr.symm.trans (eq.trans (exit_den γ)))).elim
    · exact loop
  · exact (Ref.Der.botEq ..).conseqEq (fun γ w hw => (hp ⟨γ, w, hw⟩).elim)

theorem unguarded_nonunique (I : Ref.Model N S W) :
    let t : Ref.RTm I [] (.prod (.arr .unit) (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
    (∀ u : Ref.RTm I [] (.arr .unit) (.lab (.arr .unit)),
      (t.ssubst (.pair .stoup u)).den .unit = u.den .unit) ∧
    ¬ Equivalent (stop (I := I) (Γ := [])) spin := by
  constructor
  · intro u
    rfl
  · intro h
    have eq := (equivalent_iff _ (fun _ => .inl rfl) (fun γ => .inr (spin_den γ))).mp h
      .unit ⟨SepAlg.emp, trivial⟩
    exact Tree.bot_ne_ret _ ((spin_den _).symm.trans eq.symm)

end Silmaril.SSA.AssertionCompleteness.Proofs
