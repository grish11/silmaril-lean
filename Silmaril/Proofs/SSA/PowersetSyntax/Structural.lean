module

public import Silmaril.SSA.PowersetSyntax.Blocks

/-! # Rearranging finite structural blocks -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

open _root_.SSA

variable {S : Sig} {D : Language S} {A : Sequents D} {Γ : Ctx S} {L M : S.LTy} {P : S.CTy}
    {Δ : List D.Kind} {a : D.Kind} {ρ : Names D Γ Δ}
    {U V W : Refine D Δ P} {Q R : Label D Δ L} {H : Relation D Γ L P}

theorem refl : Below A P U U := by
  cases P
  · exact fun _ => .refl _
  · exact .refl _

theorem trans (h : Below A P U V) (j : Below A P V W) : Below A P U W := by
  cases P
  · exact fun p => (h p).trans (j p)
  · exact Entails.trans h j

private theorem frame_mono (h : Below A P U V) (F : Form D Δ) :
    Below A P (frame P U F) (frame P V F) := by
  cases P
  · exact fun p => (h p).star (.refl _)
  · exact Entails.star h (.refl _)

private theorem join_mono {X : Refine D Δ P} (h : Below A P U V) (j : Below A P W X) :
    Below A P (join P U W) (join P V X) := by
  cases P
  · exact fun p => .join ((h p).trans (.inl _ _)) ((j p).trans (.inr _ _))
  · exact Entails.join (.trans h (.inl _ _)) (.trans j (.inr _ _))

private theorem hide_mono {U V : Refine D (a :: Δ) P} (h : Below A P U V) :
    Below A P (hide P U) (hide P V) := by
  cases P
  · exact fun p => (Entails.sub _ (h p)).ex_mono
  · exact Entails.ex_mono h

theorem frame_up (Q : Label D Δ L) (F : Form D Δ) :
    Label.up (a := a) (frame (.lab L) Q F) = frame (.lab L) (Label.up Q) F.up := by
  funext p
  change ((Q p).ren _).star (F.up.ren (Rename.lift Slot.next)) = _
  rw [Form.up_lift]
  rfl

theorem frame_pair (K : Label D Δ L) (J : Label D Δ M) (F : Form D Δ) :
    frame (.lab (.prod L M)) (Label.pair K J) F =
      Label.pair (frame (.lab L) K F) (frame (.lab M) J F) := by
  funext p
  cases p <;> rfl

private theorem frame_hide (U : Refine D (a :: Δ) P) (F : Form D Δ) :
    Below A P (frame P (hide P U) F) (hide P (frame P U F.up)) := by
  cases P with
  | reg => exact Entails.starEx U F
  | lab L =>
    intro p
    change Entails A _ (((U p).ren Rename.swap).star (F.up.up.ren Rename.swap)).ex
    rw [Form.up_swap]
    exact .starEx _ _

private theorem frame_join (U V : Refine D Δ P) (F : Form D Δ) :
    Below A P (frame P (join P U V) F) (join P (frame P U F) (frame P V F)) := by
  cases P
  · exact fun _ => .starJoin _ _ _
  · exact Entails.starJoin _ _ _

private theorem hide_join (U V : Refine D (a :: Δ) P) :
    Below A P (hide P (join P U V)) (join P (hide P U) (hide P V)) := by
  cases P
  · exact fun _ => Entails.ex_join _ _
  · exact Entails.ex_join _ _

theorem head (h : H Δ ρ U Q) : Block A H Δ ρ U Q :=
  ⟨U, refl, .leaf (.leaf ⟨_, h, refl (P := .lab L)⟩)⟩

theorem strengthen (h : Block A H Δ ρ V Q) (sub : Below A P U V) : Block A H Δ ρ U Q := by
  obtain ⟨W, k, c⟩ := h
  exact ⟨W, trans sub k, c⟩

private theorem narrow_clause (h : Clause (Narrowed A H) Δ ρ U Q) (sub : Below A (.lab L) Q R) :
    Clause (Narrowed A H) Δ ρ U R := by
  induction h with
  | leaf h => obtain ⟨_, h, k⟩ := h; exact .leaf ⟨_, h, trans k sub⟩
  | exists_ _ ih => exact .exists_ (ih (fun p => Entails.sub _ (sub p)))

theorem narrow (h : Block A H Δ ρ U Q) (sub : Below A (.lab L) Q R) : Block A H Δ ρ U R := by
  obtain ⟨V, k, c⟩ := h
  refine ⟨V, k, ?_⟩
  clear k
  induction c with
  | leaf h => exact .leaf (narrow_clause h sub)
  | empty h => exact .empty h
  | either _ _ i j => exact .either i j

private theorem either (h : Block A H Δ ρ U Q) (j : Block A H Δ ρ V Q) :
    Block A H Δ ρ (join P U V) Q := by
  obtain ⟨_, hx, cx⟩ := h
  obtain ⟨_, hy, cy⟩ := j
  exact ⟨_, join_mono hx hy, .either cx cy⟩

private theorem quantify {U : Refine D (a :: Δ) P}
    (h : Block A H (a :: Δ) ρ.up U (Label.up Q)) : Block A H Δ ρ (hide P U) Q := by
  obtain ⟨V, k, c⟩ := h
  refine strengthen ?_ (hide_mono k)
  clear k
  induction c with
  | leaf h => exact ⟨_, refl, .leaf (.exists_ h)⟩
  | empty h =>
    cases P with
    | lab _ => exact h.elim
    | reg => cases h; exact ⟨.bot, Entails.exLeft (.bot _), .empty rfl⟩
  | either _ _ i j => exact strengthen (either i j) (hide_join _ _)

private theorem clause_raw (h : Clause (Narrowed A H) Δ ρ U Q) : Closure A H Δ ρ U Q := by
  induction h with
  | leaf h =>
    obtain ⟨_, h, sub⟩ := h
    exact .conseq (.head h) refl sub
  | exists_ _ ih => exact .exists_ ih

theorem expand (h : Block A H Δ ρ U Q) : Closure A H Δ ρ U Q := by
  obtain ⟨V, k, c⟩ := h
  refine .conseq ?_ k refl
  clear k
  induction c with
  | leaf h => exact clause_raw h
  | empty h => exact .empty h
  | either _ _ a b => exact .either a b

variable (hf : ∀ Δ ρ U Q F, H Δ ρ U Q → Block A H Δ ρ (frame P U F) (frame (.lab L) Q F))

include hf

private theorem frame_clause (h : Clause (Narrowed A H) Δ ρ U Q) (F : Form D Δ) :
    Block A H Δ ρ (frame P U F) (frame (.lab L) Q F) := by
  induction h with
  | leaf h =>
    obtain ⟨_, h, sub⟩ := h
    exact narrow (hf _ _ _ _ F h) (frame_mono sub F)
  | exists_ _ ih =>
    have b := ih F.up
    rw [← frame_up] at b
    exact strengthen (quantify b) (frame_hide _ _)

theorem frame_block (h : Block A H Δ ρ U Q) (F : Form D Δ) :
    Block A H Δ ρ (frame P U F) (frame (.lab L) Q F) := by
  obtain ⟨V, k, c⟩ := h
  refine strengthen ?_ (frame_mono k F)
  clear k
  induction c with
  | leaf h => exact frame_clause hf h F
  | empty h =>
    cases P with
    | lab _ => exact h.elim
    | reg => cases h; exact ⟨.bot, Entails.starBot F, .empty rfl⟩
  | either _ _ i j => exact strengthen (either i j) (frame_join _ _ _)

theorem order_blocks (h : Closure A H Δ ρ U Q) : Block A H Δ ρ U Q := by
  induction h with
  | head k => exact head k
  | empty h => exact ⟨_, refl, .empty h⟩
  | conseq _ pre post ih => exact strengthen (narrow ih post) pre
  | either _ _ i j => exact either i j
  | exists_ _ ih => exact quantify ih
  | frame_ F _ ih => exact frame_block hf ih F

end Silmaril.SSA.PowersetSyntax.Proofs
