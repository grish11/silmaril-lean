module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Effects

/-!
# Changing the distinguished grade in Neel Krishnaswami's C3

`Ref.EffAlg` contains the implications used by soundness but does not
impose the identity equations of the prose. These new constructions
work with that interface. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Grades

open _root_.SSA Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W}

/-- Change only the designated identity. No law in the port constrains it. -/
abbrev rebase (e : EffAlg I) (g : ∀ Γ, e.E Γ) : EffAlg I :=
  { e with one := fun {Γ} => g Γ }

/-- Read the very same judgement and grade in the original algebra. -/
def restore (e : EffAlg I) (g : ∀ Γ, e.E Γ) : Judg I (rebase e g) → Judg I e
  | .reg m L r P ε => .reg m L r P ε
  | .lab m L t M => .lab m L t M
  | .eqReg L r s P => .eqReg L r s P
  | .eqLab L t u M => .eqLab L t u M

/-- An algebra with a designated identity satisfying none of the
predicates and a pure grade available separately. -/
abbrev weakIdentity (I : Model N S W) : EffAlg I :=
  rebase (SpawnLaws.observationEffects I) (fun _ => False)

/-- All three hypotheses of `Nested.PureEffects` fail. Weakening
always produces the pure grade and comparison only relates true grades. -/
abbrev sparse (I : Model N S W) : EffAlg I :=
  { weakIdentity I with
    wk := fun _ => True
    le := fun _ a b => a ∧ b
    pred_wk := fun _ _ _ => trivial
    pred_le := fun _ _ _ _ h _ => h.1 }

/-- There is just one grade, and no grade guarantees anything. -/
def blind (I : Model N S W) : EffAlg I where
  E _ := Unit
  one := ()
  seq _ _ := ()
  join _ _ := ()
  star _ := ()
  act _ _ := ()
  inhale := ()
  exhale := ()
  observe := ()
  new := ()
  par := ()
  wk _ := ()
  le _ _ _ := True
  pred _ _ := False
  pred_seq _ _ _ := False.elim
  pred_join _ _ _ := False.elim
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ _ := id
  ro_act _ _ := False.elim
  det_act _ _ := False.elim
  not_inhale _ := id
  not_ro_exhale := id
  not_ro_new := id
  not_par _ := id

/-- Silent divergence with an arbitrary payload and an arbitrary exit record. -/
def loop {Γ : Ctx S} {l : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) : Reg S Γ l :=
  .app (.fix .stoup (.snd .stoup)) v

end Silmaril.SSA.MorphismCompleteness.Grades
