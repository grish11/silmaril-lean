module

public import Silmaril.Calculi.Forth.Institution.Open.Defs
import Silmaril.Proofs.Calculi.Forth.Institution.Open

/-! # Adequacy, compositionality and consequences of open Forth observations -/

public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Effects Denotation Elgot

/-- Equality of observation assignments identifies the entire institutions,
including reduct, satisfaction, and every common projection. -/
theorem treeFinite_eq : treeFinite = finite :=
  congrArg (Observation.mk finite.Result) (funext fun _ => funext fun _ =>
    Set.ext fun ⟨_, _⟩ => returns_iff)

theorem setFinite_eq : setFinite = finite :=
  congrArg (Observation.mk finite.Result) (funext fun t => funext fun ws =>
    Set.ext fun ⟨s, o⟩ => mem_code t.rules t.spec ws s o)

theorem Exit.observed_iff (t : System) (c : Config t.sig.Atom t.sig.Name t.sig.Op t.World)
    (e : Exit t) : Exit.observed t (tree t.rules c) e ↔ Exit.operational t c e := by
  cases e with
  | returned _ => exact returns_iff
  | blocked => exact mayBlock_iff
  | diverged => exact mayDiverge_iff

theorem treePaths_eq : treePaths = paths :=
  congrArg (Observation.mk paths.Result) (funext fun t => funext fun ws =>
    Set.ext fun ⟨s, e⟩ => Exit.observed_iff t (t.start ws s) e)

variable {A P W B : Type} {spec : PrimSpec A P W} {t u : ITree.Tree (Event A P W) B}

theorem returns_mono (h : ITree.TraceLE t u) {x : B} (ret : Returns spec t x) :
    Returns spec u x := Proofs.returns_mono h ret

theorem block_mono (h : ITree.TraceLE t u) (hb : MayBlock spec t) : MayBlock spec u :=
  Proofs.block_mono h hb

namespace Model

universe v
variable {X : Alphabet} (M : Model X System.sig) (p q : List X.Word)

theorem paths_eq_treePaths : M.behavior paths p = M.behavior treePaths p :=
  Set.ext fun ⟨s, e⟩ =>
    (Exit.observed_iff M.target (M.target.start (Alphabet.mapCode M.names p) s) e).symm

theorem open_le_iff :
    M.Sat openTraces (.le p q) ↔ ∀ x, ITree.TraceLE
      (M.treeFunctor.map (arrow p) x) (M.treeFunctor.map (arrow q) x) :=
  ⟨fun h x tr ht => @h (x, tr) ht, fun h ⟨x, tr⟩ ht => h x tr ht⟩

theorem open_eq_iff :
    M.Sat openTraces (.eq p q) ↔ M.treeFunctor.map (arrow p) = M.treeFunctor.map (arrow q) :=
  ⟨fun h => funext fun x => ((M.open_le_iff _ _).mp h.subset x).antisymm
      ((M.open_le_iff _ _).mp h.superset x),
    fun h => Set.ext fun ⟨x, tr⟩ => iff_of_eq (congrArg (ITree.HasTrace · tr) (congrFun h x))⟩

variable {p q} {p' q' : List X.Word}

theorem open_eq_append (hp : M.Sat openTraces (.eq p p')) (hq : M.Sat openTraces (.eq q q')) :
    M.Sat openTraces (.eq (p ++ q) (p' ++ q')) := by
  rw [M.open_eq_iff, map_append, map_append, (M.open_eq_iff _ _).mp hp, (M.open_eq_iff _ _).mp hq]

theorem open_le_append (hp : M.Sat openTraces (.le p p')) (hq : M.Sat openTraces (.le q q')) :
    M.Sat openTraces (.le (p ++ q) (p' ++ q')) := by
  rw [M.open_le_iff, map_append, map_append]
  exact fun x => ((M.open_le_iff _ _).mp hp x).bind ((M.open_le_iff _ _).mp hq)

theorem elgot_of_open_eq {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m]
    [LawfulElgotMonad m] (h : M.Handler m) (eq : M.Sat openTraces (.eq p q)) :
    (M.elgotFunctor h).map (arrow p) = (M.elgotFunctor h).map (arrow q) := by
  unfold elgotFunctor
  rw [← treeSemantics_fold M.target.sig M.target.rules h]
  exact congrArg (foldFunctor M.target.sig h).map ((M.open_eq_iff _ _).mp eq)

/-- The universe of targets here contains the open request monad itself. -/
theorem open_eq_iff_all_handlers :
    M.Sat openTraces (.eq p q) ↔ ∀ (m : Type → Type 1) [Monad m] [LawfulMonad m]
      [Iterate m] [LawfulElgotMonad m] (h : M.Handler m),
      (M.elgotFunctor h).map (arrow p) = (M.elgotFunctor h).map (arrow q) :=
  ⟨fun eq _ _ _ _ _ h => M.elgot_of_open_eq h eq, fun eq => (M.open_eq_iff _ _).mpr (eq _ request)⟩

theorem finite_le_of_open (h : M.Sat openTraces (.le p q)) : M.Sat finite (.le p q) :=
  fun ⟨s, o⟩ hp => (M.finite_iff_returns q s o).mpr (returns_mono
    ((M.open_le_iff _ _).mp h (.ok s)) ((M.finite_iff_returns p s o).mp hp))

theorem finite_of_open {φ : Sentence X} (h : M.Sat openTraces φ) : M.Sat finite φ := by
  cases φ with
  | le _ _ => exact M.finite_le_of_open h
  | eq _ _ => exact Set.Subset.antisymm (M.finite_le_of_open h.subset) (M.finite_le_of_open h.superset)

theorem paths_eq_of_open (h : M.Sat openTraces (.eq p q)) : M.Sat paths (.eq p q) := by
  rw [← treePaths_eq]
  exact Set.ext fun ⟨s, e⟩ => iff_of_eq (congrArg (Exit.observed M.target · e)
    (congrFun ((M.open_eq_iff _ _).mp h) (.ok s)))

theorem finite_le_of_paths (h : M.Sat paths (.le p q)) : M.Sat finite (.le p q) :=
  fun ⟨s, o⟩ hp => @h (s, .returned o) hp

theorem finite_of_paths {φ : Sentence X} (h : M.Sat paths φ) : M.Sat finite φ := by
  cases φ with
  | le _ _ => exact M.finite_le_of_paths h
  | eq _ _ => exact Set.Subset.antisymm (M.finite_le_of_paths h.subset) (M.finite_le_of_paths h.superset)

/-- Inline one call, even if its body invokes the same name recursively. -/
theorem open_inline (n : X.Name) (ws : List X.Word)
    (entry : M.target.rules.dict (M.names.name n) = some (Alphabet.mapCode M.names ws)) :
    M.Sat openTraces (.eq [.call n] ws) :=
  (M.open_eq_iff _ _).mpr (Proofs.inline_arrow M n ws entry)

end Model
end Silmaril.Calculi.Forth.Institution
