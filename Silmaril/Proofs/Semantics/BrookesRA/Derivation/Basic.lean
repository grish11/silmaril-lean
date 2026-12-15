module

public import Silmaril.Semantics.BrookesRA.Derivation.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Derivation.Proofs

open Silmaril.Semantics.While.Syntax
variable {L V A G S X Y : Type} {M : Model}

theorem close_origin {P : Frame L V → Prop} {t : Frame L V} :
    Close M P t ↔ ∃ s, P s ∧ Close M (· = s) t := by
  constructor
  · intro h
    induction h with
    | seed v p => exact ⟨_, p, .seed v rfl⟩
    | step _ r v ih =>
      obtain ⟨s, p, h⟩ := ih
      exact ⟨s, p, h.step r v⟩
  · rintro ⟨s, p, h⟩
    exact close_mono (fun _ _ r => r) (fun u (eq : u = s) => eq.symm ▸ p) h

theorem bind_iff {P : Behavior L V M X} {f : X → Behavior L V M Y} {u : Frame L V} {y : Y} :
    (bind P f).accepts u y ↔ ∃ s t x, P.accepts s x ∧ (f x).accepts t y ∧ Then M s t u := by
  constructor
  · intro h
    obtain ⟨_, ⟨s, t, x, hs, ht, le, rfl⟩, hc⟩ := close_origin.mp h
    exact ⟨s, t, x, hs, ht, le, hc⟩
  · rintro ⟨s, t, x, hs, ht, le, hc⟩
    exact close_origin.mpr ⟨_, ⟨s, t, x, hs, ht, le, rfl⟩, hc⟩

theorem parallel_iff {P : Behavior L V M X} {Q : Behavior L V M Y} {u : Frame L V}
    {x : X} {y : Y} :
    (parallel P Q).accepts u (x, y) ↔ ∃ s t, P.accepts s x ∧ Q.accepts t y ∧ Weave M s t u := by
  constructor
  · intro h
    obtain ⟨v, ⟨s, t, hs, ht, sh, lo, hi⟩, hc⟩ := close_origin.mp h
    exact ⟨s, t, hs, ht, v, sh, lo, hi, hc⟩
  · rintro ⟨s, t, hs, ht, v, sh, lo, hi, hc⟩
    exact close_origin.mpr ⟨v, ⟨s, t, hs, ht, sh, lo, hi⟩, hc⟩

variable {act : A → While.Action L V M S} {test : G → Source.Term L V M S Bool}
  {merge : S → S → S → S} {c : PCmd A G} {x y : S} {t : Frame L V}

theorem accepts_of_derives (h : Derives act test merge c x t y) :
    (While.denote act test merge c x).accepts t y := by
  induction h with
  | skip h | atom h => exact h
  | seq _ _ k ih jh => exact bind_iff.mpr ⟨_, _, _, ih, jh, k⟩
  | @ite g p q b _ _ _ _ _ flag _ k ih =>
    cases b <;> exact bind_iff.mpr ⟨_, _, _, flag, ih, k⟩
  | stop flag done k =>
    apply (While.loop_unfold ..).mpr
    exact bind_iff.mpr ⟨_, _, false, flag, done, k⟩
  | more flag _ _ k j ih jh =>
    apply (While.loop_unfold ..).mpr
    refine bind_iff.mpr ⟨_, _, true, flag, ?_, j⟩
    exact bind_iff.mpr ⟨_, _, _, ih, jh, k⟩
  | par _ _ sh done k ih jh =>
    exact bind_iff.mpr ⟨_, _, (_, _), parallel_iff.mpr ⟨_, _, ih, jh, sh⟩, done, k⟩

theorem derives_of_accepts (h : (While.denote act test merge c x).accepts t y) :
    Derives act test merge c x t y := by
  induction c generalizing x t y with
  | skip => exact .skip h
  | atom _ => exact .atom h
  | seq p q ih jh =>
    obtain ⟨_, _, _, hs, ht, k⟩ := bind_iff.mp h
    exact .seq (ih hs) (jh ht) k
  | ite g p q ih jh =>
    obtain ⟨_, _, b, flag, ht, k⟩ := bind_iff.mp h
    cases b
    · exact .ite flag (jh ht) k
    · exact .ite flag (ih ht) k
  | whileDo g p ih =>
    obtain ⟨n, h⟩ := h
    induction n generalizing x t y with
    | zero => exact h.elim
    | succ n jh =>
      obtain ⟨_, _, b, flag, ht, k⟩ := bind_iff.mp h
      cases b
      · exact .stop flag ht k
      · obtain ⟨_, _, _, hp, hq, j⟩ := bind_iff.mp ht
        exact .more flag (ih hp) (jh hq) j k
  | par p q ih jh =>
    obtain ⟨_, _, ⟨_, _⟩, hw, done, k⟩ := bind_iff.mp h
    obtain ⟨_, _, hp, hq, sh⟩ := parallel_iff.mp hw
    exact .par (ih hp) (jh hq) sh done k

/-- Equality at every open trace, input and returned private state. -/
theorem derives_iff : Derives act test merge c x t y ↔
    (While.denote act test merge c x).accepts t y := by
  exact ⟨accepts_of_derives, derives_of_accepts⟩

/-- Pointwise replacement of atoms and guards lifts through every source
constructor, including unbounded finite iteration and nested forks. -/
theorem derives_mono {act' : A → While.Action L V M S}
    {test' : G → Source.Term L V M S Bool}
    (atoms : ∀ a s, included (act a s) (act' a s))
    (guards : ∀ g s, included (test g s) (test' g s))
    (h : Derives act test merge c x t y) : Derives act' test' merge c x t y := by
  induction h with
  | skip h => exact .skip h
  | atom h => exact .atom (atoms _ _ _ _ h)
  | seq _ _ k ih jh => exact .seq ih jh k
  | ite flag _ k ih => exact .ite (guards _ _ _ _ flag) ih k
  | stop flag done k => exact .stop (guards _ _ _ _ flag) done k
  | more flag _ _ k j ih jh => exact .more (guards _ _ _ _ flag) ih jh k j
  | par _ _ sh done k ih jh => exact .par ih jh sh done k

end Silmaril.Semantics.BrookesRA.Derivation.Proofs
