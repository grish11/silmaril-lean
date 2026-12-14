module

public import Silmaril.Calculi.Forth.Institution.Observed.Defs
import Silmaril.Proofs.Calculi.Forth.Institution.Observed

/-! # Projecting executions and recovering the original Forth institution -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Silmaril.Logic.Institution

variable {X Y : Alphabet}

namespace Model

variable {T : Type*} {sig : T → Alphabet} {B : Observation sig} {O : T → Type*}

theorem le_project (M : Model X sig) (view : ∀ t, B.Result t → O t → Prop)
    {p q : List X.Word} (h : M.Sat B (.le p q)) : M.Sat (B.project view) (.le p q) :=
  fun _ ⟨r, hr, hv⟩ => ⟨r, h hr, hv⟩

theorem sat_project (M : Model X sig) (view : ∀ t, B.Result t → O t → Prop)
    {φ : Sentence X} (h : M.Sat B φ) : M.Sat (B.project view) φ := by
  cases φ with
  | le _ _ => exact M.le_project view h
  | eq _ _ => exact Set.Subset.antisymm (M.le_project view h.subset) (M.le_project view h.superset)

theorem mem_finite (M : Model X System.sig) (ws : List X.Word)
    (s : M.target.Store) (o : M.target.Reply) :
    (s, o) ∈ M.behavior finite ws ↔ ∃ n, Effects.Runs M.target.rules M.target.spec n
      (M.target.start (Alphabet.mapCode M.names ws) s) (.inl o) := Iff.rfl

theorem lift_reduct (σ : X ⟶ Y) (M : Model Y Presentation.sig) :
    (M.reduct σ).lift = M.lift.reduct σ := rfl

theorem behavior_lift (M : Model X Presentation.sig) (ws : List X.Word) :
    M.lift.behavior stackOnly ws = M.behavior legacy ws :=
  Proofs.behavior_lift M ws

theorem sat_lift_iff (M : Model X Presentation.sig) (φ : Sentence X) :
    M.lift.Sat stackOnly φ ↔ M.Sat legacy φ := by
  cases φ <;> simp only [Sat, Observational.Sentence.Holds, behavior_lift] <;> rfl

end Model

/-- Keep every alphabet and sentence. Lift each legacy model to a system
with a trivial world, observing its executions through the original interface. -/
def liftInstitution : Inst.Hom legacyInstitution stackOnly.institution where
  Φ := 𝟭 Alphabet
  η.app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (Model.lift M)),
    fun M φ => (M.as.sat_lift_iff φ).symm⟩
  η.naturality _ _ _ := Corridor.ext rfl (Discrete.functor_ext fun _ => rfl)

end Silmaril.Calculi.Forth.Institution
