module

public import Silmaril.SSA.PowersetSyntax.Test
import Silmaril.Proofs.SSA.PowersetSyntax.Normalize

/-! # The test as an invariant of every bare sequent and instruction cover -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

open _root_.SSA

variable {S : Sig} {D : Language S} {Δ Ξ : List D.Kind} {A : Sequents D}

private theorem test_sub (U : Form D Δ) (σ : Sub D Δ Ξ) : (U.sub σ).test = U.test := by
  induction U generalizing Ξ with
  | bin op _ _ i j => cases op <;> simp [Form.sub, Form.test, i, j]
  | bind _ _ ih => exact ih _
  | _ => rfl

theorem entail_test {U V : Form D Δ} (covers : RespectsTest A) (h : Entails A U V) : U.test → V.test := by
  induction h with
  | given h => exact covers h
  | sub σ _ ih => rw [test_sub, test_sub]; exact ih
  | exLeft _ ih => simpa only [Form.up, Form.ren, test_sub, Form.ex, Form.test] using ih
  | exRight _ ih => simpa only [Form.up, Form.ren, test_sub, Form.ex, Form.test] using ih
  | replace e f U =>
    change True ∧ (U.inst e).test → (U.inst f).test
    unfold Form.inst
    rw [test_sub, test_sub]
    exact And.right
  | starEx U F =>
    change U.test ∧ F.test → U.test ∧ F.up.test
    rw [Form.up, Form.ren, test_sub]
    exact id
  | refl => exact id
  | trans _ _ i j => exact fun u => j (i u)
  | bot => exact False.elim
  | top | eqRefl | value => exact fun _ => trivial
  | left | unit => exact And.left
  | right => exact And.right
  | meet _ _ i j => exact fun u => ⟨i u, j u⟩
  | inl => exact Or.inl
  | inr => exact Or.inr
  | join _ _ i j => exact fun u => Or.elim u i j
  | comm => exact fun u => ⟨u.2, u.1⟩
  | assoc => exact fun u => ⟨u.1.1, u.1.2, u.2⟩
  | unit' => exact fun u => ⟨u, trivial⟩
  | star _ _ i j => exact fun u => ⟨i u.1, j u.2⟩
  | starBot => exact And.left
  | starJoin => exact fun u => u.1.elim (fun a => .inl ⟨a, u.2⟩) (fun b => .inr ⟨b, u.2⟩)
  | cell => exact fun u => u.1.1.elim

variable {Γ : Ctx S} {L : S.LTy} {C : Contracts D} {ρ : Names D Γ Δ}
    {U : Refine D Δ .reg} {Q : Label D Δ L} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : Reg S (S.etrg f :: Γ) L}

private theorem clause_test {R : Relation D (S.etrg f :: Γ) L .reg}
    (h : Clause (OpStep (C f) v R) Δ ρ U Q) : Form.test U → (C f).pre.test := by
  induction h with
  | leaf s =>
    obtain ⟨e, F, rfl, _⟩ := s
    intro a
    simpa only [Contract.input, test_sub] using a.1
  | exists_ _ ih => exact ih

theorem op_test (covers : RespectsTest A) (h : Typing A C (.op f v r) Δ ρ U Q) :
    Form.test U → (C f).pre.test := by
  obtain ⟨V, e, c⟩ := op_inversion.mp h
  suffices V.test → (C f).pre.test from fun u => this (entail_test covers e u)
  clear e
  change Refine D Δ .reg at V
  induction c with
  | leaf c => exact clause_test c
  | empty h => cases h; exact False.elim
  | either _ _ i j => exact fun a => Or.elim a i j

end Silmaril.SSA.PowersetSyntax.Proofs
