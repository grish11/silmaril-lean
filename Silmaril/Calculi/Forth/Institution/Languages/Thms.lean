module

public import Silmaril.Calculi.Forth.Institution.Languages.Defs
import Silmaril.Proofs.Calculi.Forth.Institution.Languages

/-! # Transport of Forth observations across concrete dialects -/

public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Alphabet Silmaril.Logic.Institution.Observational

variable {X Y : Alphabet}

/-- A compiler with an exact, injective encoding of observations preserves
and reflects both kinds of sentence. The target syntax need not be Forth. -/
theorem Model.sat_map_iff {T : Type*} {sig : T → Alphabet} (M : Model X sig)
    (B : Observation sig) {C : Type} {O : Type*} (compile : List X.Word → C)
    (obs : C → Set O) (view : B.Result M.target → O) (inj : Function.Injective view)
    (exactImage : ∀ ws, obs (compile ws) = view '' M.behavior B ws) (φ : Sentence X) :
    Sentence.Holds obs (φ.map compile) ↔ M.Sat B φ := by
  cases φ <;> simp only [Sentence.map, Sentence.Holds, Sat, exactImage,
    (Set.image_injective.mpr inj).eq_iff, Set.image_subset_image_iff inj]

theorem encode_injective (f : X ⟶ Y) (h : Function.Injective f.atom) :
    Function.Injective (encode f) :=
  Proofs.encode_injective f h

/-- Surjectivity covers every target input. No restrictions on names or opcodes. -/
theorem behavior_image {A B : Presentation} (f : A ⟶ B) (h : Function.Surjective f.map.atom)
    (ws : List A.sig.Word) :
    legacy.behavior B (mapCode f.map ws) = encode f.map '' legacy.behavior A ws :=
  Proofs.behavior_image f h ws

theorem Model.behavior_retarget (M : Model X Presentation.sig) {B : Presentation}
    (f : M.target ⟶ B) (h : Function.Surjective f.map.atom) (ws : List X.Word) :
    (M.retarget B f.map).behavior legacy ws = encode f.map '' M.behavior legacy ws := by
  change legacy.behavior B (mapCode (M.names ≫ f.map) ws) = _
  rw [mapCode_comp, behavior_image f h]; rfl

theorem Model.sat_retarget_iff (M : Model X Presentation.sig) {B : Presentation}
    (f : M.target ⟶ B) (h : Function.Bijective f.map.atom) (φ : Sentence X) :
    (M.retarget B f.map).Sat legacy φ ↔ M.Sat legacy φ := by
  simpa only [Sentence.map_id, id_eq, Sat] using M.sat_map_iff legacy id
    ((M.retarget B f.map).behavior legacy) (encode f.map) (encode_injective f.map h.1)
    (M.behavior_retarget f h.2) φ

theorem hidden_map (σ : X ⟶ Y) (ws : List X.Word) :
    mapCode (Presentation.nameMap σ) (hidden ws) = hidden (mapCode σ ws) :=
  Proofs.hidden_map σ ws

theorem hide_natural (σ : X ⟶ Y) :
    hide X ⋙ rename (Presentation.nameMap σ) = rename σ ⋙ hide Y :=
  Functor.hext (fun _ => rfl) (fun _ _ ws => heq_of_eq (hidden_map σ ws))

theorem Model.behavior_hidden (M : Model X Presentation.sig) (ws : List X.Word) :
    M.hidden.behavior legacy (Institution.hidden ws) = M.behavior legacy ws :=
  (congrArg (legacy.behavior M.target.named.model) (hidden_map M.names ws)).trans
    (Set.ext fun ⟨_, _⟩ => Presentation.hide_eval_iff.symm)

theorem Model.sat_hidden_iff (M : Model X Presentation.sig) (φ : Sentence X) :
    M.hidden.Sat legacy (φ.map Institution.hidden) ↔ M.Sat legacy φ := by
  cases φ <;> simp only [Sat, Sentence.Holds, Sentence.map, behavior_hidden] <;> rfl

theorem Model.mem_legacy_iff_of_run (M : Model X Presentation.sig) {ws : List X.Word}
    {s : List M.target.sig.Atom} {o r : Outcome M.target.sig.Atom} {n : Nat}
    (h : M.target.machine.run n ⟨mapCode M.names ws, s, []⟩ = some o) :
    (s, r) ∈ M.behavior legacy ws ↔ o = r :=
  ⟨(run_sound h).deterministic, fun eq => eq ▸ run_sound h⟩

/-- All finite budgets of the raw interpreter, including faults. -/
theorem mem_lower_iff (R : RawLanguage) (ws : List R.Token) (s : List R.model.sig.Atom)
    (o : Outcome R.model.sig.Atom) :
    (s, o) ∈ legacy.behavior R.model (R.lower ws) ↔ ∃ n, R.run n ws s = some o :=
  eval_iff_run

end Silmaril.Calculi.Forth.Institution
