module

public import Silmaril.Semantics.BrookesRA.While.Defs

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.While.Proofs

open Silmaril.Semantics.While
variable {L V S X Y A G : Type} {M : Model}
  {test : Source.Term L V M S Bool} {body : Action L V M S}

theorem bind_exists {p : Behavior L V M X} {f : X → Behavior L V M Y}
    {g : Nat → X → Behavior L V M Y}
    (h : ∀ x t y, (f x).accepts t y ↔ ∃ n, (g n x).accepts t y)
    (t : Frame L V) (y : Y) :
    (bind p f).accepts t y ↔ ∃ n, (bind p (g n)).accepts t y := by
  constructor
  · apply close_least (Q := fun s => ∃ n, (bind p (g n)).accepts s y)
    · rintro _ v ⟨s, u, x, hs, hu, rest⟩
      obtain ⟨n, hn⟩ := (h x u y).mp hu
      exact ⟨n, .seed v ⟨s, u, x, hs, hn, rest⟩⟩
    · rintro _ _ ⟨n, hn⟩ r v
      exact ⟨n, (bind p (g n)).stable hn r v⟩
  · rintro ⟨n, hn⟩
    exact bind_mono (fun _ _ hp => hp) (fun x u z hg => (h x u z).mpr ⟨n, hg⟩) t y hn

theorem loop_unfold (s : S) (t : Frame L V) (x : S) :
    (loop test body s).accepts t x ↔
      (branch test (sequence body (loop test body)) ret s).accepts t x := by
  have step : (branch test (sequence body (loop test body)) ret s).accepts t x ↔
      ∃ n, (approx test body (n + 1) s).accepts t x := by
    apply bind_exists (g := fun n (b : Bool) => if b then sequence body (approx test body n) s else ret s)
    intro b u y
    cases b
    · exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
    · exact bind_exists (g := approx test body) (fun _ _ _ => Iff.rfl) u y
  rw [step]
  constructor
  · rintro ⟨_ | n, h⟩
    · exact h.elim
    · exact ⟨n, h⟩
  · exact fun ⟨n, h⟩ => ⟨n + 1, h⟩

/-- Least pre-fixed point in the pointwise trace inclusion order. -/
theorem loop_least {q : Action L V M S}
    (h : ∀ s, included (branch test (sequence body q) ret s) (q s)) :
    ∀ s, included (loop test body s) (q s) := by
  have bound (n : Nat) : ∀ s, included (approx test body n s) (q s) := by
    induction n with
    | zero => exact fun _ _ _ hf => hf.elim
    | succ n ih =>
      intro s t x ht
      apply h s t x
      apply bind_mono (fun _ _ v => v) _ t x ht
      intro b
      cases b
      · exact fun _ _ v => v
      · exact bind_mono (fun _ _ v => v) ih
  exact fun s t x ⟨n, hn⟩ => bound n s t x hn

theorem sequential_agrees (act : A → Action L V M S)
    (check : G → Source.Term L V M S Bool) (merge : S → S → S → S) (c : Syntax.Cmd A G) :
    denote act check merge c.toPar =
      Syntax.Cmd.fold ret act sequence (fun g => branch (check g)) (fun g => loop (check g)) c := by
  exact Syntax.Cmd.fold_toPar _ _ _ _ _ _ c

theorem fragment_agrees {act : A → Action L V M S} {check : G → Source.Term L V M S Bool}
    {merge : S → S → S → S} {c : Syntax.PCmd A G} {p : Source.Term L V M S S}
    (h : Fragment act check merge c p) : denote act check merge c = p := by
  induction h with
  | skip => rfl
  | atom => rfl
  | seq _ _ hl hr | ite _ _ _ hl hr | par _ _ hl hr =>
    rw [← hl, ← hr]
    rfl

end Silmaril.Semantics.BrookesRA.While.Proofs
