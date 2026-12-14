module

public import Silmaril.Semantics.BrookesRA.While.Thms

/-! Finite source derivations for parallel WHILE. These are open-trace
rules, including environmental interference and the chosen RA rewrites. -/

@[expose] public section

namespace Silmaril.Semantics.BrookesRA.Derivation

open Silmaril.Semantics.While.Syntax
variable {L V A G S : Type} {M : Model}

/-- Concatenate, then take any finite sequence of valid rewrites. -/
def Then (M : Model) (s t u : Frame L V) : Prop :=
  s.last ≤ t.first ∧ Close M (· = append s t) u

/-- Shuffle before closing. The joined private state is returned separately. -/
def Weave (M : Model) (s t u : Frame L V) : Prop :=
  ∃ v, Brookes.Shuffle s.word t.word v.word ∧
    infAt (opening v.word) s.first t.first v.first ∧
    v.last = join s.last t.last ∧ Close M (· = v) u

/-- Input private state, open RA trace and output private state.
The loop rules have no fuel. Only finite derivations are admitted. -/
inductive Derives (act : A → While.Action L V M S)
    (test : G → Source.Term L V M S Bool) (merge : S → S → S → S) :
    PCmd A G → S → Frame L V → S → Prop where
  | skip {x t y} : (ret (M := M) x).accepts t y → Derives act test merge .skip x t y
  | atom {a x t y} : (act a x).accepts t y → Derives act test merge (.atom a) x t y
  | seq {p q x y z s t u} : Derives act test merge p x s y →
      Derives act test merge q y t z → Then M s t u → Derives act test merge (.seq p q) x u z
  | ite {g p q b x y s t u} : (test g x).accepts s b →
      Derives act test merge (if b then p else q) x t y →
      Then M s t u → Derives act test merge (.ite g p q) x u y
  | stop {g p x y s t u} : (test g x).accepts s false → (ret (M := M) x).accepts t y →
      Then M s t u → Derives act test merge (.whileDo g p) x u y
  | more {g p x y z r s t v u} : (test g x).accepts r true →
      Derives act test merge p x s y → Derives act test merge (.whileDo g p) y t z →
      Then M s t v → Then M r v u → Derives act test merge (.whileDo g p) x u z
  | par {p q x y z a s t v r u} : Derives act test merge p x s y →
      Derives act test merge q x t z → Weave M s t v →
      (ret (M := M) (merge x y z)).accepts r a → Then M v r u →
      Derives act test merge (.par p q) x u a

end Silmaril.Semantics.BrookesRA.Derivation
