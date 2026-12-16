module

public import Silmaril.SSA.UnconditionalConsequence.Separation
public import Silmaril.SSA.SameBaseConsequence.Return

/-! # The unconditional equation in label, lexical, strict, ANF and flat syntax -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA _root_.SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u z

namespace Rescan

open Silmaril.SSA.SameBaseConsequence

/-- The input remains open. The one-exit embedding must reflect
equality to keep the categorical counterexample. -/
theorem transfer {L : Language.{1, 0, 0} Sig} (F : Freyd.Fragment.{u, u, u+1, z} L)
    (q : Sentence L signature)
    (h : ∀ M : Categorical (Type u) signature,
      ((F.categoricalIsos (Type u)).room signature).Sat M q ↔ categorical.Sat M rewrite) :
    ((F.monadicIsos (Type u)).room signature).Entails ∅ q ∧
      ¬ ((F.categoricalIsos (Type u)).room signature).Entails ∅ q :=
  ⟨fun M _ => (h ((embed _ _).obj M)).mpr (monadic_valid M (fun _ e => e.elim)),
   fun t => witness_fails ((h Countdown.witness).mp (t Countdown.witness (fun _ e => e.elim)))⟩

theorem label_separation :
    let q := rewrite.translate toLabel
    ((Freyd.lab.monadicIsos (Type u)).room signature).Entails ∅ q ∧
      ¬ ((Freyd.lab.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails ∅ q :=
  transfer Freyd.lab _ (fun M => sat_label M rewrite)

theorem lexical_separation :
    let q := rewrite.translate toLexical.equation
    ((Freyd.lexical.monadicIsos (Type u)).room signature).Entails ∅ q ∧
      ¬ ((Freyd.lexical.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails ∅ q :=
  transfer Freyd.lexical _ (fun M => sat_lexical M rewrite)

theorem anf_separation :
    let q := rewrite.translate toAnf.equation
    ((Freyd.anfRegion.monadicIsos (Type u)).room signature).Entails ∅ q ∧
      ¬ ((Freyd.anfRegion.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails ∅ q :=
  transfer Freyd.anfRegion _ (fun M => sat_anf M rewrite)

theorem strict_separation :
    let q := rewrite.translate toStrict.equation
    ((Freyd.strictRegion.monadicIsos (Type u)).room signature).Entails ∅ q ∧
      ¬ ((Freyd.strictRegion.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails ∅ q :=
  transfer Freyd.strictRegion _ (fun M => sat_strict M rewrite)

theorem program_separation :
    let q := rewrite.translate toProgram.equation
    ((Freyd.program.monadicIsos (Type u)).room signature).Entails ∅ q ∧
      ¬ ((Freyd.program.{u,u,u+1}.categoricalIsos (Type u)).room signature).Entails ∅ q :=
  transfer Freyd.program _ (fun M => sat_program M rewrite)

end Rescan

end Silmaril.SSA.UnconditionalConsequence
