module

public import Silmaril.Semantics.SparcTso.Execution.Thms
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms
public import Silmaril.Semantics.SparcTso.Footprint.Thms
public import Silmaril.Semantics.Pomset.Thms

/-!
# SPARC TSO: executions compose sequentially

`(σ, σ') ∈ Exec(P₁)` and `(σ', σ'') ∈ Exec(P₂)` give `(σ, σ'') ∈ Exec(P₁;P₂)`. The
proof uses `FP.seq` on `P₁ · P₂` split at the left events, the concatenation of
the two linearisations, and the footstep `(σ₁,τ₁) ◁ (σ₂,τ₂)`. Its side condition
`[σ₁|τ₁] ⇑ σ₂` holds because both states are contained in the intermediate state
`σ' = [σ|τ₁]`; nothing beyond the two executions is assumed.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Phased

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

/-! ## Linearisations as event lists -/

theorem eq_map_inl_of_no_inr {α β : Type*} : ∀ (l : List (α ⊕ β)), (∀ w, Sum.inr w ∉ l) →
    l = (l.filterMap Sum.getLeft?).map Sum.inl
  | [], _ => rfl
  | .inl a :: l, h => by
      simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
      exact congrArg _ (eq_map_inl_of_no_inr l fun w hw => h w (List.mem_cons_of_mem _ hw))
  | .inr b :: _, h => absurd (List.mem_cons_self) (h b)

theorem lin_events {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Lin P Λ) :
    ∃ es : List P.E, Λ = es.map .inl ∧ es.Nodup ∧ (∀ e, e ∈ es) ∧
      es.Pairwise fun a b => ¬ P.lt b a := by
  obtain ⟨⟨hex, hord⟩, hno⟩ := h
  refine ⟨Λ.filterMap Sum.getLeft?, eq_map_inl_of_no_inr Λ hno, ?_, ?_, ?_⟩
  · have hnd : Λ.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      rcases hi : Λ.get i with a | w
      · obtain ⟨k, -, hk⟩ := hex a
        rw [hk i hi, hk j (hij.symm.trans hi)]
      · exact absurd (hi ▸ List.get_mem Λ i) (hno w)
    rw [eq_map_inl_of_no_inr Λ hno] at hnd
    exact hnd.of_map _
  · intro e
    obtain ⟨i, hi, -⟩ := hex e
    have : Sum.inl e ∈ Λ := hi ▸ List.get_mem Λ i
    rw [eq_map_inl_of_no_inr Λ hno] at this
    simpa using this
  · have hpw : Λ.Pairwise fun x y => ∀ a b, x = .inl a → y = .inl b → ¬ P.lt b a := by
      rw [List.pairwise_iff_get]
      intro i j hij a b ha hb hba
      exact absurd (hord j i b a hb ha hba) (Nat.lt_asymm hij)
    rw [eq_map_inl_of_no_inr Λ hno, List.pairwise_map] at hpw
    exact hpw.imp fun h => h _ _ rfl rfl

/-! ## The two halves of `P₁ · P₂` -/

variable (P₁ P₂ : Pomset.{u} (Act Loc Val))

/-- The left events of `P₁ · P₂`. -/
def isLeftE (e : (concat P₁ P₂).E) : Prop := e.isLeft = true

def leftIso : Iso P₁ ((concat P₁ P₂).induced (isLeftE P₁ P₂)) where
  toEquiv :=
    { toFun := fun a => ⟨.inl a, rfl⟩
      invFun := fun x => match x with
        | ⟨.inl a, _⟩ => a
        | ⟨.inr _, h⟩ => absurd h Bool.false_ne_true
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a | b, h⟩
        · rfl
        · exact absurd h Bool.false_ne_true }
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def rightIso : Iso P₂ ((concat P₁ P₂).induced fun e => ¬ isLeftE P₁ P₂ e) where
  toEquiv :=
    { toFun := fun b => ⟨.inr b, Bool.false_ne_true⟩
      invFun := fun x => match x with
        | ⟨.inr b, _⟩ => b
        | ⟨.inl _, h⟩ => absurd rfl h
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a | b, h⟩
        · exact absurd rfl h
        · rfl }
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

/-! ## State algebra -/

section States

variable {σ σ' a₁ b₁ a₂ b₂ : BState Loc Val}

theorem upd_apply' (σ τ : BState Loc Val) (l : Locs Loc) : upd σ τ l = (τ l).or (σ l) :=
  BState.upd_apply σ τ l

theorem seqOk_of_sub (h₁ : BState.Sub a₁ σ) (h₂ : BState.Sub a₂ (upd σ b₁)) :
    SeqOk (a₁, b₁) (a₂, b₂) := by
  intro l x y hx hy
  dsimp only at hx hy
  have hx' : upd σ b₁ l = some x := by
    rw [upd_apply'] at hx ⊢
    cases hb : b₁ l with
    | some c => rw [hb] at hx; exact hx
    | none => rw [hb] at hx; simp only [Option.none_or] at hx ⊢; exact h₁ l x hx
  have := h₂ l y hy
  rw [hx'] at this
  exact Option.some.inj this

theorem sub_seq (h₁ : BState.Sub a₁ σ) (h₂ : BState.Sub a₂ (upd σ b₁)) :
    BState.Sub (Footstep.seq (a₁, b₁) (a₂, b₂)).1 σ := by
  intro l c hc
  simp only [Footstep.seq, BState.union, BState.sdiff] at hc
  cases ha : a₁ l with
  | some d => rw [ha] at hc; exact Option.some.inj hc ▸ h₁ l d ha
  | none =>
      rw [ha, Option.none_or] at hc
      cases hb : b₁ l with
      | some _ => rw [hb] at hc; simp at hc
      | none =>
          rw [hb] at hc
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hc
          have := h₂ l c hc
          rw [upd_apply', hb, Option.none_or] at this
          exact this

theorem upd_upd (σ b₁ b₂ : BState Loc Val) : upd (upd σ b₁) b₂ = upd σ (upd b₁ b₂) := by
  funext l
  simp only [upd_apply']
  cases b₂ l <;> cases b₁ l <;> rfl

theorem zeta_seqFst {s₁ s₂ : Footstep Loc Val} (h₁ : Zeta s₁.1) (h₂ : Zeta s₂.1) :
    Zeta (Footstep.seq s₁ s₂).1 := by
  intro x e he
  simp only [Footstep.seq, BState.union, BState.sdiff] at he
  cases h : s₁.1 (.buf x) with
  | some d => rw [h] at he; exact h₁ x e (h.trans he)
  | none =>
      rw [h, Option.none_or] at he
      split at he
      · simp at he
      · exact h₂ x e he

theorem zeta_upd' {σ τ : BState Loc Val} (hσ : Zeta σ) (hτ : Zeta τ) : Zeta (upd σ τ) := by
  intro x e he
  rw [upd_apply'] at he
  cases h : τ (.buf x) with
  | some d => rw [h] at he; exact hτ x e (h.trans he)
  | none => rw [h, Option.none_or] at he; exact hσ x e he

end States

/-! ## Composition -/

variable [DecidableEq Loc]

theorem exec_concat {σ σ' σ'' : BState Loc Val} (h₁ : (σ, σ') ∈ Exec P₁)
    (h₂ : (σ', σ'') ∈ Exec P₂) : (σ, σ'') ∈ Exec (concat P₁ P₂) := by
  obtain ⟨hσ, Λ₁, hL₁, ⟨a₁, b₁⟩, ⟨hfp₁, hz₁, hz₁'⟩, hsub₁, hσ'⟩ := h₁
  obtain ⟨-, Λ₂, hL₂, ⟨a₂, b₂⟩, ⟨hfp₂, hz₂, hz₂'⟩, hsub₂, hσ''⟩ := h₂
  dsimp only at hσ hσ' hσ'' hsub₁ hsub₂ hfp₁ hfp₂ hz₁ hz₁' hz₂ hz₂'
  subst hσ''
  subst hσ'
  obtain ⟨es₁, rfl, hnd₁, hall₁, hpw₁⟩ := lin_events hL₁
  obtain ⟨es₂, rfl, hnd₂, hall₂, hpw₂⟩ := lin_events hL₂
  have hfp₁' := (FP.iso_iff (leftIso P₁ P₂) _ _).2 hfp₁
  have hfp₂' := (FP.iso_iff (rightIso P₁ P₂) _ _).2 hfp₂
  have hok : SeqOk (a₁, b₁) (a₂, b₂) := seqOk_of_sub hsub₁ hsub₂
  have hfp := FP.seq (concat P₁ P₂) (isLeftE P₁ P₂)
    (by rintro (a | a) (b | b) ha hb <;> trivial)
    _ _ _ _ hfp₁' hfp₂' hok
  refine ⟨hσ, _, ?_, _, ⟨hfp, zeta_seqFst hz₁ hz₂, zeta_upd' hz₁' hz₂'⟩, sub_seq hsub₁ hsub₂,
    upd_upd σ b₁ b₂⟩
  have heq : ((es₁.map Sum.inl).map (Slot.map (leftIso P₁ P₂))).map (Slot.lift _) ++
      ((es₂.map Sum.inl).map (Slot.map (rightIso P₁ P₂))).map (Slot.lift _) =
      ((es₁.map Sum.inl ++ es₂.map Sum.inr : List (concat P₁ P₂).E).map Sum.inl) := by
    clear hL₁ hL₂ hfp₁ hfp₂ hfp₁' hfp₂' hfp hall₁ hall₂ hnd₁ hnd₂ hpw₁ hpw₂
    induction es₁ with
    | nil =>
        show _ = List.map Sum.inl (List.map Sum.inr es₂)
        induction es₂ with
        | nil => rfl
        | cons b es₂ ih => exact congrArg (List.cons _) ih
    | cons a es₁ ih => exact congrArg (List.cons _) ih
  rw [heq]
  refine lin_of_pairwise _ ?_ ?_ ?_
  · refine List.Nodup.append (hnd₁.map Sum.inl_injective) (hnd₂.map Sum.inr_injective) ?_
    intro x hx₁ hx₂
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hx₂
    exact Sum.inr_ne_inl hb
  · rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hall₁ a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hall₂ b))
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 hpw₁, List.pairwise_map.2 hpw₂, ?_⟩
    intro x hx y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
    exact id

/-- `Exec(P₁);Exec(P₂) ⊆ Exec(P₁;P₂)`. -/
theorem exec_seq {σ σ' σ'' : BState Loc Val} (h₁ : (σ, σ') ∈ Exec P₁)
    (h₂ : (σ', σ'') ∈ Exec P₂) : (σ, σ'') ∈ Exec (seq P₁ P₂) := by
  rw [Exec.iso (seqOfFinite P₁ P₂ (Exec.finite_events h₁))]
  exact exec_concat P₁ P₂ h₁ h₂

end Silmaril.Proofs.Semantics.SparcTso.Phased
