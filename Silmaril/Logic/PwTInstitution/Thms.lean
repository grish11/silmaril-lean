module

public import Silmaril.Logic.PwTInstitution.Defs
public import Silmaril.Logic.Institution.Morphism
import Silmaril.Proofs.Logic.PwTInstitution.Laws

/-! # Institution laws for PwT denotation queries -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution

open CategoryTheory Silmaril.Semantics Silmaril.Logic.Institution
variable {S T U : Signature}

theorem rename_regs (f : S ⟶ T) (s : PwT.Stmt) :
    (rename f s).usedRegs = s.usedRegs.map (resolve f.reg) :=
  Proofs.Logic.PwTInstitution.rename_regs f s

theorem rename_locs (f : S ⟶ T) (s : PwT.Stmt) :
    (rename f s).usedLocs = s.usedLocs.map (resolve f.loc) :=
  Proofs.Logic.PwTInstitution.rename_locs f s

theorem rename_scoped (f : S ⟶ T) {s : PwT.Stmt} (h : Scoped S s) : Scoped T (rename f s) :=
  Proofs.Logic.PwTInstitution.rename_scoped f h

@[simp] theorem rename_id (S : Signature) (s : PwT.Stmt) : rename (𝟙 S) s = s :=
  Proofs.Logic.PwTInstitution.rename_id S s

@[simp] theorem rename_inclusion (S : Signature) (s : PwT.Stmt) : rename (inclusion S) s = s :=
  Proofs.Logic.PwTInstitution.rename_inclusion S s

theorem rename_comp (f : S ⟶ T) (g : T ⟶ U) {s : PwT.Stmt} (h : Scoped S s) :
    rename (f ≫ g) s = rename g (rename f s) :=
  Proofs.Logic.PwTInstitution.rename_comp f g h

def translate (f : S ⟶ T) (φ : Sentence S) : Sentence T :=
  ⟨φ.thread, rename f φ.stmt, rename_scoped f φ.scope, φ.complete⟩

@[simp] theorem translate_id (φ : Sentence S) : translate (𝟙 S) φ = φ := by
  cases φ
  simp [translate]

theorem translate_comp (f : S ⟶ T) (g : T ⟶ U) (φ : Sentence S) :
    translate (f ≫ g) φ = translate g (translate f φ) := by
  simp only [translate, rename_comp f g φ.scope]

@[simp] theorem reduct_id : Model.reductFunctor (𝟙 S) = 𝟭 (Model S) := rfl

theorem reduct_comp (f : S ⟶ T) (g : T ⟶ U) :
    Model.reductFunctor (f ≫ g) = Model.reductFunctor g ⋙ Model.reductFunctor f := rfl

/-- Exact named results, including the entire indexed transformer, survive reduct. -/
theorem results_translate (D : Semantics) (f : S ⟶ T) (M : Model T) (φ : Sentence S) :
    results D M (translate f φ) = results D (M.reduct f) φ := by
  simp only [results, translate, Model.reduct, rename_comp f M.binding φ.scope]

theorem satisfaction (D : Semantics) (f : S ⟶ T) (M : Model T) (φ : Sentence S) :
    Satisfies D M (translate f φ) ↔ Satisfies D (M.reduct f) φ := by
  rw [Satisfies, results_translate, Satisfies]

theorem results_mono (D : Semantics) {M N : Model S} (h : M ⟶ N) (φ : Sentence S) :
    results D M φ ⊆ results D N φ := by
  rintro P ⟨mem, den, full⟩
  exact ⟨h.down.2 mem, h.down.1 ▸ den, full⟩

/-- Singleton admission recovers the underlying judgment exactly. -/
theorem singleton_iff (D : Semantics) (P : PwT.Model) (φ : Sentence S) :
    Satisfies D ⟨inclusion S, {P}⟩ φ ↔
      D.denotes φ.thread φ.stmt P ∧ (φ.complete = true → D.complete P) := by
  simp [Satisfies, results, Set.Nonempty]

def institution (D : Semantics) : Signature ⥤ Room where
  obj S := ⟨Sentence S, Cat.of (Model S), Satisfies D⟩
  map f := ⟨translate f, Model.reductFunctor f, satisfaction D f⟩
  map_id _ := Room.hom_ext (funext translate_id) reduct_id
  map_comp f g := Room.hom_ext (funext (translate_comp f g)) (reduct_comp f g)

def coqInstitution : Inst := ⟨Signature, institution coq⟩

/-- Direct interface to the Coq-backed semantics for a closed frontend. -/
theorem ofStmt_iff (α : PwT.ThreadId) (s : PwT.Stmt) (P : PwT.Model) :
    (coqInstitution.I.obj concrete).Sat ⟨inclusion concrete, {P}⟩ (ofStmt α s false) ↔
      PwT.Denotes α s P := by
  change Satisfies coq _ _ ↔ _
  rw [singleton_iff]
  simp [coq, ofStmt]

/-- Register assignment has empty event support and acts by substitution. -/
theorem assign_iff (α : PwT.ThreadId) (r : PwT.Reg) (m : PwT.Expr) (P : PwT.Model) :
    (coqInstitution.I.obj concrete).Sat ⟨inclusion concrete, {P}⟩
      (ofStmt α (.assign r m) false) ↔ PwT.Assign P r m := by
  rw [ofStmt_iff]
  exact ⟨fun h => by cases h; assumption, PwT.Denotes.assign⟩

end Silmaril.Logic.PwTInstitution
