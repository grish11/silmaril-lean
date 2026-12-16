module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Defs
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Iteration

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

section Tree

variable {Act X Y : Type} {R : Act → Type}

private def Rel (t u : Tree R X) : Prop := Leaf u ∧ SameReturn t u

private theorem returned (x : X) : Rel (Tree.ret (R := R) x) (.ret x) :=
  ⟨.inr ⟨x, rfl⟩, fun _ => Iff.rfl⟩

private theorem bind {t u : Tree R X} {f g : X → Tree R Y} (h : Rel t u) (eq : ∀ x, Rel (f x) (g x)) :
    Rel (t.bind f) (u.bind g) := by
  refine ⟨?_, AssertionFlowcharts.Proofs.same_bind h.2 (fun x _ => (eq x).2)⟩
  rcases h.1 with rfl | ⟨y, rfl⟩
  · exact .inl (Tree.bot_bind ..)
  · rw [Tree.ret_bind]; exact (eq y).1

private theorem loop {f g : X → Tree R (Y ⊕ X)} (h : ∀ x, Rel (f x) (g x)) (x : X) :
    Rel (Tree.dagger f x) (Tree.dagger g x) := by
  refine ⟨?_, AssertionFlowcharts.Proofs.loop_congr (P := fun _ => True)
    (fun _ _ _ _ => trivial) (fun z _ => (h z).2) trivial⟩
  by_cases b : Tree.dagger g x = ⊥
  · exact .inl b
  obtain ⟨z, _, stop, eq⟩ := Tree.dagger_ne_bot b
  rw [eq, Tree.dagger_fix]
  rcases (h z).1 with e | ⟨y | x', e⟩
  · rw [e, Tree.bot_bind]; exact .inl rfl
  · rw [e, Tree.ret_bind]; exact .inr ⟨y, rfl⟩
  · exact (stop _ e).elim

private theorem eq_of_leaf {t u : Tree R X} (h : Rel t u) (ht : Leaf t) : u = t := by
  rcases ht with rfl | ⟨x, rfl⟩
  · rcases h.1 with eq | ⟨y, eq⟩
    · exact eq
    · exact (Tree.bot_ne_ret _ ((h.2 y).mpr eq)).elim
  · exact (h.2 x).mp rfl

end Tree

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W) {Γ : Ctx S} {l : S.LTy} {k : S.CTy}

private theorem back (γ : I.env Γ) :
    (realize I (.app (.fix .stoup (.snd .stoup)) .unit : Reg S Γ l)).den γ = ⊥ := by
  change Tree.bind (Tree.dagger (fun x : PUnit => Tree.ret (.inr x : I.lab l ⊕ PUnit)) .unit)
    Tree.ret = _
  rw [Tree.bind_ret]
  by_contra h
  obtain ⟨z, _, stop, _⟩ := Tree.dagger_ne_bot h
  exact stop z rfl

private def Silent (l : S.LTy) : (k : S.CTy) → Sem I l k → Sem I l k → Prop
  | .lab _, t, u => ∀ x, Rel (t x) (u x)
  | .reg, t, u => Rel t u

/-- Cutting all actions preserves precisely the immediate returns. -/
private theorem silent (t : LTm S Γ l k) (γ : I.env Γ) :
    Silent I l k ((realize I t).den γ) ((realize I (cut t)).den γ) := by
  induction t with
  | stoup => exact returned
  | top => exact fun x => x.elim
  | fst _ ih => exact fun x => ih γ (.inl x)
  | snd _ ih => exact fun x => ih γ (.inr x)
  | pair _ _ it iu =>
    rintro (x | y)
    · exact it γ x
    · exact iu γ y
  | lam _ ih => exact fun x => ih (γ, x)
  | fix _ _ is' it => exact fun x => bind (loop (it γ) x) (is' γ)
  | app _ v ih => exact ih γ (I.val v γ)
  | let_ v _ ih => exact ih (γ, I.val v γ)
  | op f v r _ =>
    rw [cut, back]
    refine ⟨.inl rfl, fun y => iff_of_false ?_ (Tree.bot_ne_ret y)⟩
    intro h
    obtain ⟨_, he, _⟩ := (AssertionFlowcharts.Proofs.bind_returns ..).mp h
    exact Tree.ret_ne_node _ _ _ he.symm
  | letpair v _ ih => exact ih ((γ, (I.val v γ).1), (I.val v γ).2)
  | case v _ _ ir is' =>
    simp only [cut, realize, RTm.den]
    cases I.val v γ with
    | inl a => exact ir (γ, a)
    | inr b => exact is' (γ, b)
  | abort v => exact (I.val v γ).elim
  | @slet _ _ _ c _ _ it iu =>
    cases c with
    | lab _ => exact fun x => bind (iu γ x) (it γ)
    | reg => exact bind (iu γ) (it γ)

theorem cut_eq {r : Reg S Γ l} {γ : I.env Γ} (h : Leaf ((realize I r).den γ)) :
    (realize I (cut r)).den γ = (realize I r).den γ :=
  eq_of_leaf (silent I r γ) h

theorem cut_pure (t : LTm S Γ l k) : Pure (cut t) := by
  induction t <;> simp_all only [Pure, cut, fragment, and_self]

theorem pure_units (t : LTm S Γ l k) :
    Pure t → fragment True (fun f => S.esrc f = .unit ∧ S.etrg f = .unit) t := by
  induction t <;> simp only [Pure, fragment] at * <;> grind

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
