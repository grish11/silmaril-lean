module

public import Silmaril.SSA.PowersetSyntax.Typing
import Silmaril.Proofs.SSA.PowersetSyntax.Structural

/-! # Eliminate frames at every program constructor, then order the derivation -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

open _root_.SSA

variable {S : Sig} {D : Language S} {A : Sequents D} {C : Contracts D}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t : LTm S Γ L P}
    {Δ : List D.Kind} {ρ : Names D Γ Δ} {U : Refine D Δ P} {Q : Label D Δ L}

private theorem frame_guard {a : D.Kind} {v w : Expr D Δ a} {U : Form D Δ}
    {H : Relation D Γ L .reg} {F : Form D Δ}
    (h : Block A H Δ ρ ((U.meet (.eq v w)).star F) Q) :
    Block A H Δ ρ ((U.star F).meet (.eq v w)) Q :=
  strengthen h (Entails.frame_eq U F v w)

theorem frame_head (A : Sequents D) (C : Contracts D) (t : LTm S Γ L P) :
    ∀ Δ ρ U Q F, Head C (Block A) t Δ ρ U Q →
      Normal A C t Δ ρ (frame P U F) (frame (.lab L) Q F) := by
  induction t <;> intro Δ ρ U Q F h
  case stoup => exact head (congrArg (fun K => frame _ K F) h)
  case top => exact head trivial
  case abort => exact head trivial
  case fst t ih =>
    obtain ⟨V, h⟩ := h
    have k := frame_block ih h F
    rw [frame_pair] at k
    exact head ⟨_, k⟩
  case snd t ih =>
    obtain ⟨V, h⟩ := h
    have k := frame_block ih h F
    rw [frame_pair] at k
    exact head ⟨_, k⟩
  case pair s t i j =>
    obtain ⟨V, Y, rfl, a, b⟩ := h
    exact head ⟨_, _, frame_pair _ _ _, frame_block i a F, frame_block j b F⟩
  case fix s t i j =>
    obtain ⟨K, a, b⟩ := h
    have k := frame_block j b F
    rw [frame_pair] at k
    exact head ⟨_, frame_block i a F, k⟩
  case slet s t i j =>
    obtain ⟨K, a, b⟩ := h
    exact head ⟨_, frame_block i a F, frame_block j b F⟩
  case lam r ih =>
    have k := frame_block ih h F.up
    rw [← frame_up] at k
    exact head k
  case app t v ih =>
    obtain ⟨K, a, rfl⟩ := h
    refine head ⟨_, frame_block ih a F, ?_⟩
    change ((K .arg).inst _).star F = ((K .arg).inst _).star (F.up.inst _)
    rw [Form.up_inst]
  case let_ v r ih =>
    have k := frame_block ih h F.up
    rw [← frame_up] at k
    exact head (frame_guard k)
  case letpair v r ih =>
    have k := frame_block ih h F.up.up
    rw [← frame_up, ← frame_up] at k
    exact head (frame_guard k)
  case case v r s i j =>
    obtain ⟨a, b⟩ := h
    have x := frame_block i a F.up
    have y := frame_block j b F.up
    rw [← frame_up] at x y
    exact head ⟨frame_guard x, frame_guard y⟩
  case op f v r ih =>
    obtain ⟨e, G, rfl, a⟩ := h
    have k := frame_block ih a F.up
    rw [← frame_up] at k
    refine strengthen (head ⟨e, G.star F, rfl, ?_⟩) (Entails.assoc _ _ _)
    exact strengthen k (Entails.assoc_rev _ _ _)

theorem normal_frame (h : Normal A C t Δ ρ U Q) (F : Form D Δ) :
    Normal A C t Δ ρ (frame P U F) (frame (.lab L) Q F) :=
  frame_block (frame_head _ _ t) h F

private theorem replace_wrap (t : LTm S Γ L P)
    (h : Head C (Closure A) t = Head C (Block A) t) : Typing A C t = Normal A C t := by
  unfold Typing Normal
  rw [h]
  funext Δ ρ U Q
  exact propext ⟨order_blocks (frame_head A C t), expand⟩

theorem normalize (A : Sequents D) (C : Contracts D) (t : LTm S Γ L P) :
    Typing A C t = Normal A C t := by
  induction t <;> apply replace_wrap <;> simp only [Typing, Normal, Head] at * <;> simp only [*]

private theorem narrow_op (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (r : Reg S (S.etrg f :: Γ) L) :
    Narrowed A (OpStep (C f) v (Normal A C r)) = OpStep (C f) v (Normal A C r) := by
  funext Δ ρ U Q
  apply propext
  constructor
  · rintro ⟨R, ⟨e, F, hu, k⟩, h⟩
    exact ⟨e, F, hu, narrow k (fun p => Entails.sub _ (h p))⟩
  · intro k
    exact ⟨Q, k, refl⟩

theorem op_inversion {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : Reg S (S.etrg f :: Γ) L} {U : Form D Δ} :
    Typing A C (.op f v r) Δ ρ U Q ↔
      ∃ V, Entails A U V ∧ Cover (OpStep (C f) v (Normal A C r)) ρ Q V := by
  rw [normalize]
  change (∃ V, Entails A U V ∧ Cover (Narrowed A (OpStep (C f) v (Normal A C r))) ρ Q V) ↔ _
  rw [narrow_op]

end Silmaril.SSA.PowersetSyntax.Proofs
