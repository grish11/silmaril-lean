module

public import Silmaril.Semantics.BrookesRA.Profile.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Profile.Proofs

open Derivation
variable {L V X Y S A G : Type} {M : Model}

/-- Generating edits can change messages and views, but never word length. -/
theorem generating_length {s t : Frame L V} (h : Generating s t) :
    s.word.length = t.word.length := by
  cases h <;> simp [outside, addSuffix, mapMem, Frame.pulled]

theorem return_length {x y : X} {t : Frame L V} (m : M = .null ∨ M = .generating)
    (h : (ret (M := M) x).accepts t y) : t.word.length = 1 := by
  apply close_least (Q := fun u => u.word.length = 1) _ _ h
  · rintro s _ ⟨_, _, _, rfl⟩
    rfl
  · intro s u hs r _
    rcases m with rfl | rfl
    · exact r.elim
    · exact (generating_length r).symm.trans hs

/-- One counterexample to both neutrality laws of N and G (Table 1). -/
theorem neutrality_fails {a : View L} {μ : Memory L V} (h : Initial a μ)
    (m : M = .null ∨ M = .generating) (x : X) :
    bind (ret (L := L) (V := V) (M := M) x) ret ≠ ret x := by
  have hret := ret_hits (M := M) (initial_wellFormed h) (initial_down h) x
  have v := idle_valid (initial_wellFormed h) (initial_down h)
  have hh : (bind (ret (M := M) x) ret).accepts ⟨a, [(μ, μ), (μ, μ)], a⟩ x :=
    Close.seed (two_valid v v le_rfl le_rfl).1 ⟨_, _, x, hret, hret, le_rfl, rfl⟩
  intro eq
  rw [eq] at hh
  have bad := return_length m hh
  change 2 = 1 at bad
  cases bad

theorem then_abstract {s t u : Frame L V} (h : Then .concrete s t u) :
    Then .abstract s t u := by
  exact ⟨h.1, concrete_into_abstract h.2⟩

theorem weave_abstract {s t u : Frame L V} (h : Weave .concrete s t u) :
    Weave .abstract s t u := by
  obtain ⟨v, sh, lo, hi, h⟩ := h
  exact ⟨v, sh, lo, hi, concrete_into_abstract h⟩

theorem bind_abstract {p : Behavior L V .concrete X} {q : Behavior L V .abstract X}
    {f : X → Behavior L V .concrete Y} {g : X → Behavior L V .abstract Y}
    (h : abstracts p q) (k : ∀ x, abstracts (f x) (g x)) : abstracts (bind p f) (bind q g) := by
  intro u y hu
  obtain ⟨s, t, x, hs, ht, j⟩ := bind_iff.mp hu
  exact bind_iff.mpr ⟨s, t, x, h _ _ hs, k x _ _ ht, then_abstract j⟩

theorem derives_abstract {act : A → While.Action L V .concrete S}
    {act' : A → While.Action L V .abstract S}
    {test : G → Source.Term L V .concrete S Bool}
    {test' : G → Source.Term L V .abstract S Bool}
    {merge : S → S → S → S} {c : Silmaril.Semantics.While.Syntax.PCmd A G}
    {x y : S} {t : Frame L V}
    (atoms : ∀ a s, abstracts (act a s) (act' a s))
    (guards : ∀ g s, abstracts (test g s) (test' g s))
    (h : Derives act test merge c x t y) : Derives act' test' merge c x t y := by
  induction h with
  | skip h => exact .skip (concrete_into_abstract h)
  | atom h => exact .atom (atoms _ _ _ _ h)
  | seq _ _ k ih jh => exact .seq ih jh (then_abstract k)
  | ite flag _ k ih => exact .ite (guards _ _ _ _ flag) ih (then_abstract k)
  | stop flag done k =>
    exact .stop (guards _ _ _ _ flag) (concrete_into_abstract done) (then_abstract k)
  | more flag _ _ k j ih jh =>
    exact .more (guards _ _ _ _ flag) ih jh (then_abstract k) (then_abstract j)
  | par _ _ sh done k ih jh =>
    exact .par ih jh (weave_abstract sh) (concrete_into_abstract done) (then_abstract k)

theorem ret_abstract (x : X) : abstracts (ret (L := L) (V := V) x) (ret x) := by
  exact fun _ _ h => concrete_into_abstract h

theorem rmw_abstract [Countable V] (l : L) (φ : V → Option V) :
    abstracts (rmw l φ) (rmw l φ) := by
  exact fun _ _ h => concrete_into_abstract h

theorem binary_abstract {p q : Behavior L V .concrete X} {r s : Behavior L V .abstract X}
    (op : X → X → Y) (hp : abstracts p r) (hq : abstracts q s) :
    abstracts (While.binary op p q) (While.binary op r s) := by
  exact bind_abstract hp fun x => bind_abstract hq fun y => ret_abstract (op x y)

theorem value_abstract [Countable V] (e : Silmaril.Semantics.While.VExpr L V) :
    abstracts (While.value e) (While.value e) := by
  induction e with
  | val v => exact ret_abstract v
  | var l => exact rmw_abstract l _
  | bin op _ _ ih jh => exact binary_abstract op ih jh

theorem guard_abstract [Countable V] (e : Silmaril.Semantics.While.BExpr L V) :
    abstracts (While.guard e) (While.guard e) := by
  induction e with
  | lit b => exact ret_abstract b
  | rel op l r => exact binary_abstract op (value_abstract l) (value_abstract r)
  | not _ ih => exact bind_abstract ih fun b => ret_abstract (!b)
  | conn op _ _ ih jh => exact binary_abstract op ih jh

variable [Countable V] {f : X → Behavior L V .concrete Unit} {g : X → Behavior L V .abstract Unit}

theorem program_abstract (ext : ∀ a, abstracts (f a) (g a))
    (c : Silmaril.Semantics.While.PProgram L V X) :
    abstracts (While.program f c) (While.program g c) := by
  have atoms (a : Silmaril.Semantics.While.Atom L V X) :
      abstracts (While.atom f a) (While.atom g a) := by
    cases a with
    | extra x => exact ext x
    | assign l e =>
      exact bind_abstract (value_abstract e) (fun _ _ _ h => concrete_into_abstract h)
  intro t y h
  apply accepts_of_derives
  exact derives_abstract (fun a _ => atoms a) (fun b _ => guard_abstract b) (derives_of_accepts h)

theorem readsAfter_abstract (ext : ∀ a, abstracts (f a) (g a))
    {c : Silmaril.Semantics.While.PProgram L V X} {l : L} {a : View L} {μ : Memory L V} {x : V}
    (h : While.readsAfter f c l a μ x) : While.readsAfter g c l a μ x := by
  obtain ⟨ρ, b, hb⟩ := h
  exact ⟨ρ, b, bind_abstract (program_abstract ext c) (fun _ => rmw_abstract l _) _ _ hb⟩

end Silmaril.Semantics.BrookesRA.Profile.Proofs
