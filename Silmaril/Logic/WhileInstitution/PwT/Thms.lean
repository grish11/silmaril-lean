module

public import Silmaril.Logic.WhileInstitution.PwT.Defs
public import Silmaril.Logic.Institution.Faithful
import Silmaril.Proofs.Logic.WhileInstitution.PwT.Syntax

/-! # Deep PwT queries in parallel WHILE -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.PwT

open CategoryTheory Institution
open PwTInstitution (Signature)
open Silmaril.Semantics.PwT.Frontend (Command Names)

variable {S T U : Signature}

@[simp] theorem decode_encode (c : Command) : decode (encode c) = some c :=
  Proofs.Logic.WhileInstitution.PwT.decode_encode c

theorem encode_injective : Function.Injective encode := by
  intro a b h
  simpa using congrArg decode h

theorem decode_eq_some_iff (p : Program) (c : Command) : decode p = some c ↔ encode c = p :=
  ⟨Proofs.Logic.WhileInstitution.PwT.decode_sound p c, fun h => h ▸ decode_encode c⟩

theorem decode_isSome (p : Program) : (decode p).isSome ↔ LoopFree p :=
  Proofs.Logic.WhileInstitution.PwT.decode_isSome p

theorem encode_rename (f : Names) (c : Command) :
    encode (c.rename f) = rename f (encode c) :=
  Proofs.Logic.WhileInstitution.PwT.encode_rename f c

theorem decode_rename (f : Names) (p : Program) :
    decode (rename f p) = (decode p).map (Command.rename f) :=
  Proofs.Logic.WhileInstitution.PwT.decode_rename f p

theorem scoped_encode (S : Signature) (c : Command) :
    Scoped S (encode c) ↔ PwTInstitution.Deep.Scoped S c :=
  Proofs.Logic.WhileInstitution.PwT.scoped_encode S c

open PwTInstitution

theorem scoped_concrete (p : Program) : Scoped concrete p := by
  induction p <;> simp only [Scoped, *] <;> simp [Deep.Scoped, concrete]

def ofProgram (α : Silmaril.Semantics.PwT.ThreadId) (p : Program) (full : Bool) : Query concrete :=
  ⟨α, p, scoped_concrete p, full⟩

def embed (φ : Deep.Sentence S) : Query S :=
  ⟨φ.thread, encode φ.command, (scoped_encode S φ.command).2 φ.scope, φ.complete⟩

@[simp] theorem deep?_embed (φ : Deep.Sentence S) : (embed φ).deep? = some φ := by
  simp [Query.deep?, check, embed, φ.scope]

theorem embed_injective : Function.Injective (embed (S := S)) := by
  intro a b h
  simpa using congrArg Query.deep? h

theorem rename_scoped (f : S ⟶ T) {p : Program} (h : Scoped S p) :
    Scoped T (rename (Deep.names f) p) :=
  Proofs.Logic.WhileInstitution.PwT.rename_scoped f h

def translate (f : S ⟶ T) (q : Query S) : Query T :=
  ⟨q.thread, rename (Deep.names f) q.program, rename_scoped f q.scope, q.complete⟩

@[simp] theorem translate_id (q : Query S) : translate (𝟙 S) q = q := by
  cases q
  simp [translate, Proofs.Logic.WhileInstitution.PwT.rename_id]

theorem translate_comp (f : S ⟶ T) (g : T ⟶ U) (q : Query S) :
    translate (f ≫ g) q = translate g (translate f q) := by
  simp only [translate, Proofs.Logic.WhileInstitution.PwT.rename_comp f g q.scope]

theorem translate_embed (f : S ⟶ T) (φ : Deep.Sentence S) :
    translate f (embed φ) = embed (Deep.translate f φ) := by
  simp only [translate, embed, Deep.translate, encode_rename]

@[simp] theorem results_embed (M : PwTInstitution.Model S) (φ : Deep.Sentence S) :
    results M (embed φ) = some (Deep.results M φ) := by
  simp [results]

theorem satisfies_embed (M : PwTInstitution.Model S) (φ : Deep.Sentence S) :
    Satisfies M (embed φ) ↔ Deep.Satisfies M φ := by
  simp [Satisfies, Deep.Satisfies]

theorem check_eq_some_iff (α : Silmaril.Semantics.PwT.ThreadId) (p : Program) (full : Bool)
    (φ : Deep.Sentence S) :
    check S α p full = some φ ↔
      α = φ.thread ∧ p = encode φ.command ∧ full = φ.complete :=
  Proofs.Logic.WhileInstitution.PwT.check_eq_some_iff α p full φ

theorem deep?_translate (f : S ⟶ T) (q : Query S) :
    (translate f q).deep? = q.deep?.map (Deep.translate f) :=
  Proofs.Logic.WhileInstitution.PwT.check_rename f q.thread q.program q.complete q.scope

theorem results_translate (f : S ⟶ T) (M : PwTInstitution.Model T) (q : Query S) :
    results M (translate f q) = results (M.reduct f) q := by
  unfold results
  rw [deep?_translate]
  cases q.deep? <;> simp [Deep.results_translate]

theorem results_isSome (M : PwTInstitution.Model S) (q : Query S) :
    (results M q).isSome ↔ LoopFree q.program :=
  Proofs.Logic.WhileInstitution.PwT.results_isSome M q

theorem loopFree_of_satisfies (M : PwTInstitution.Model S) (q : Query S)
    (h : Satisfies M q) : LoopFree q.program := by
  obtain ⟨K, hk, _⟩ := h
  exact (results_isSome M q).1 (by simp [hk])

theorem satisfaction (f : S ⟶ T) (M : PwTInstitution.Model T) (q : Query S) :
    Satisfies M (translate f q) ↔ Satisfies (M.reduct f) q := by
  simp only [Satisfies, results_translate]

/-- The original binding/candidate model category, including its enlargement arrows. -/
def institution : Signature ⥤ Room where
  obj S := ⟨Query S, Cat.of (PwTInstitution.Model S), Satisfies⟩
  map f := ⟨translate f, PwTInstitution.Model.reductFunctor f, satisfaction f⟩
  map_id _ := Room.hom_ext (funext translate_id) reduct_id
  map_comp f g := Room.hom_ext (funext (translate_comp f g)) (reduct_comp f g)

def queryInstitution : Inst := ⟨Signature, institution⟩

def deepToWhile : Inst.CoHom Deep.commandInstitution queryInstitution where
  Φ := 𝟭 Signature
  ρ.app _ := ⟨embed, 𝟭 _, satisfies_embed⟩
  ρ.naturality _ _ f := Room.hom_ext (funext fun φ => (translate_embed f φ).symm) rfl

theorem deepToWhile_faithful : deepToWhile.Faithful :=
  (show deepToWhile.ModelExpansive from fun _ M => ⟨M, rfl⟩).elemExpansive.faithful

end Silmaril.Logic.WhileInstitution.PwT
