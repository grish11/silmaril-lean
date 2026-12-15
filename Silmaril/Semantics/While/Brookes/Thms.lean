module

public import Silmaril.Semantics.While.Brookes.Defs
public import Silmaril.Semantics.While.Syntax.Thms
public import Silmaril.Semantics.Brookes.While.Thms
public import Silmaril.Semantics.Brookes.Word.Thms

/-!
# Constructor, inclusion and renaming laws for the Brookes folds

These equations preserve complete open behaviors. For contiguous observations,
rewrite constructors and apply the sequence, branch and loop completion laws.
At a parallel node only the merged trace has to run contiguously.
-/

public section

namespace Silmaril.Semantics.While.Brookes

open Silmaril.Semantics.Brookes (Behavior Command Runs Shuffle Word.eval)
open Silmaril.Semantics.Brookes.While (branch loop)
open Syntax (Cmd PCmd)

universe u v w u' v'

variable {A : Type u} {G : Type v} {Store : Type w}
variable (atom : A → Command Store) (guard : G → Behavior Store Bool)

@[simp] theorem denote_skip : denote atom guard .skip = Command.skip := rfl

@[simp] theorem denote_atom (a : A) : denote atom guard (.atom a) = atom a := rfl

@[simp] theorem denote_seq (p q : Cmd A G) :
    denote atom guard (.seq p q) = Command.seq (denote atom guard p) (denote atom guard q) := rfl

@[simp] theorem denote_ite (g : G) (p q : Cmd A G) :
    denote atom guard (.ite g p q) =
      branch (guard g) (denote atom guard p) (denote atom guard q) := rfl

@[simp] theorem denote_whileDo (g : G) (p : Cmd A G) :
    denote atom guard (.whileDo g p) = loop (guard g) (denote atom guard p) := rfl

@[simp] theorem denotePar_skip : denotePar atom guard .skip = Command.skip := rfl

@[simp] theorem denotePar_atom (a : A) : denotePar atom guard (.atom a) = atom a := rfl

@[simp] theorem denotePar_seq (p q : PCmd A G) :
    denotePar atom guard (.seq p q) =
      Command.seq (denotePar atom guard p) (denotePar atom guard q) := rfl

@[simp] theorem denotePar_ite (g : G) (p q : PCmd A G) :
    denotePar atom guard (.ite g p q) =
      branch (guard g) (denotePar atom guard p) (denotePar atom guard q) := rfl

@[simp] theorem denotePar_whileDo (g : G) (p : PCmd A G) :
    denotePar atom guard (.whileDo g p) = loop (guard g) (denotePar atom guard p) := rfl

@[simp] theorem denotePar_par (p q : PCmd A G) :
    denotePar atom guard (.par p q) =
      Command.parallel (denotePar atom guard p) (denotePar atom guard q) := rfl

/-- Sequential inclusion preserves the entire behavior, even inside a fork. -/
@[simp] theorem denotePar_toPar (c : Cmd A G) :
    denotePar atom guard c.toPar = denote atom guard c :=
  Cmd.fold_toPar _ _ _ _ _ _ c

variable {A' : Type u'} {G' : Type v'}

theorem denote_map (f : A' → A) (h : G' → G) (c : Cmd A' G') :
    denote atom guard (c.map f h) = denote (atom ∘ f) (guard ∘ h) c :=
  Cmd.fold_map f h _ _ _ _ _ c

theorem denotePar_map (f : A' → A) (h : G' → G) (c : PCmd A' G') :
    denotePar atom guard (c.map f h) = denotePar (atom ∘ f) (guard ∘ h) c :=
  PCmd.fold_map f h _ _ _ _ _ _ c

/-- A fixed list of leaves sequenced into skip has the existing word
interpretation. For atomic effects this connects to the scheduled SC bridge. -/
theorem denote_word (word : List A) :
    denote atom guard (word.foldr (fun a rest => Cmd.seq (.atom a) rest) .skip) =
      Word.eval atom word := by
  induction word <;> simp only [List.foldr_nil, List.foldr_cons, denote_skip, denote_seq,
    denote_atom, Word.eval, *]

/-- A peer may fill a gap in a child word. Requiring an isolated completion
of each child would discard such executions. -/
theorem denotePar_par_completes_iff {p q : PCmd A G} {s t : Store} :
    (denotePar atom guard (.par p q)).completes s t () ↔
      ∃ left right merged, (denotePar atom guard p).accepts left () ∧
        (denotePar atom guard q).accepts right () ∧ Shuffle left right merged ∧ Runs s merged t :=
  Command.parallel_completes_iff

end Silmaril.Semantics.While.Brookes
