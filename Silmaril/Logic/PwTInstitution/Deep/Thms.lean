module

public import Silmaril.Logic.PwTInstitution.Deep.Defs
import Silmaril.Proofs.Logic.PwTInstitution.Deep.Laws

/-! # The deep command institution and its conservative inclusion of Coq syntax -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution.Deep

open CategoryTheory Silmaril.Semantics Silmaril.Logic.Institution
open PwT.Frontend (Command)
variable {S T U : Signature}

@[simp] theorem names_id (S : Signature) : names (𝟙 S) = {} :=
  Proofs.Logic.PwTInstitution.Deep.names_id S

@[simp] theorem names_inclusion (S : Signature) : names (inclusion S) = {} :=
  Proofs.Logic.PwTInstitution.Deep.names_inclusion S

theorem rename_scoped (f : S ⟶ T) {c : Command} (h : Scoped S c) :
    Scoped T (c.rename (names f)) :=
  Proofs.Logic.PwTInstitution.Deep.rename_scoped f h

/-- Composition only needs agreement on the support of the command. -/
theorem rename_comp (f : S ⟶ T) (g : T ⟶ U) {c : Command} (h : Scoped S c) :
    c.rename (names (f ≫ g)) = (c.rename (names f)).rename (names g) :=
  Proofs.Logic.PwTInstitution.Deep.rename_comp f g h

/-- Formula lowering commutes syntactically whenever the atom contexts commute. -/
theorem lower_rename (f : PwT.Frontend.Names) (a : PwT.Frontend.Term)
    (k k' : PwT.Expr → PwT.Formula) (h : ∀ m, k' (f.atom m) = f.formula (k m)) :
    (a.rename f).lower k' = f.formula (a.lower k) :=
  Proofs.Logic.PwTInstitution.Deep.lower_rename f a k k' h

theorem test_rename (f : S ⟶ T) (a : PwT.Frontend.Term) :
    (a.rename (names f)).test = (names f).formula a.test :=
  lower_rename (names f) a _ _ (fun _ => rfl)

theorem rename_ofStmt (f : S ⟶ T) (s : PwT.Stmt) :
    (Command.ofStmt s).rename (names f) = Command.ofStmt (rename f s) := by
  rw [PwT.Frontend.rename_ofStmt, Proofs.Logic.PwTInstitution.Deep.stmt_names]

def translate (f : S ⟶ T) (φ : Sentence S) : Sentence T :=
  ⟨φ.thread, φ.command.rename (names f), rename_scoped f φ.scope, φ.complete⟩

@[simp] theorem translate_id (φ : Sentence S) : translate (𝟙 S) φ = φ := by
  cases φ
  simp [translate, PwT.Frontend.command_id]

theorem translate_comp (f : S ⟶ T) (g : T ⟶ U) (φ : Sentence S) :
    translate (f ≫ g) φ = translate g (translate f φ) := by
  simp only [translate, rename_comp f g φ.scope]

/-- Both sides denote the same physical command and filter the same named models. -/
theorem results_translate (f : S ⟶ T) (M : Model T) (φ : Sentence S) :
    results M (translate f φ) = results (M.reduct f) φ := by
  simp only [results, translate, Model.reduct, rename_comp f M.binding φ.scope]

theorem satisfaction (f : S ⟶ T) (M : Model T) (φ : Sentence S) :
    Satisfies M (translate f φ) ↔ Satisfies (M.reduct f) φ := by
  rw [Satisfies, results_translate, Satisfies]

def institution : Signature ⥤ Room where
  obj S := ⟨Sentence S, Cat.of (Model S), Satisfies⟩
  map f := ⟨translate f, Model.reductFunctor f, satisfaction f⟩
  map_id _ := Room.hom_ext (funext translate_id) reduct_id
  map_comp f g := Room.hom_ext (funext (translate_comp f g)) (reduct_comp f g)

def commandInstitution : Inst := ⟨Signature, institution⟩

theorem ofCommand_iff (α : PwT.ThreadId) (c : Command) (full : Bool) (K : Set PwT.Model) :
    (commandInstitution.I.obj concrete).Sat ⟨inclusion concrete, K⟩ (ofCommand α c full) ↔
      ∃ P ∈ K, PwT.Frontend.Result α c P ∧ (full = true → P.Complete) := by
  change Satisfies _ _ ↔ _
  simp only [Satisfies, results, Set.Nonempty, Set.mem_ofPred_eq, ofCommand, names_inclusion,
    PwT.Frontend.command_id]

theorem translate_embed (f : S ⟶ T) (φ : PwTInstitution.Sentence S) :
    translate f (embed φ) = embed (PwTInstitution.translate f φ) := by
  simp only [translate, embed, PwTInstitution.translate, rename_ofStmt]

theorem results_embed (M : Model S) (φ : PwTInstitution.Sentence S) :
    results M (embed φ) = PwTInstitution.results coq M φ := by
  simp only [results, embed, rename_ofStmt, PwT.Frontend.result_ofStmt, PwTInstitution.results, coq]

theorem satisfies_embed (M : Model S) (φ : PwTInstitution.Sentence S) :
    Satisfies M (embed φ) ↔ PwTInstitution.Satisfies coq M φ := by
  rw [Satisfies, results_embed, PwTInstitution.Satisfies]

/-- The signature and model maps are identities. -/
def coqToCommand : Inst.CoHom coqInstitution commandInstitution where
  Φ := 𝟭 Signature
  ρ.app _ := ⟨embed, 𝟭 _, satisfies_embed⟩
  ρ.naturality _ _ f := Room.hom_ext (funext fun φ => (translate_embed f φ).symm) rfl

end Silmaril.Logic.PwTInstitution.Deep
