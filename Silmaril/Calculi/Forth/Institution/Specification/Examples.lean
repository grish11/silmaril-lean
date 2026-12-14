module

public import Silmaril.Calculi.Forth.Institution.Specification.Thms
public import Silmaril.Calculi.Forth.Institution.Open.Examples

/-! # Opcode aliases and strict refinement in Forth dialects -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution.Examples

open CategoryTheory Effects Denotation

def aliasLaw : Sentence publicSig := .eq [.prim true] [.prim false]

abbrev synonyms : Specification openTraces := ⟨publicSig, {aliasLaw}⟩
abbrev channelSpec : Specification openTraces := ⟨polling.sig, ∅⟩

/-- The target has no assumed laws. Translation identifies the two opcodes,
so the source equation translates to a consequence of the empty theory. -/
def resolve : synonyms ⟶ channelSpec where
  sig := proxy.names
  mapsTo := by
    rintro φ rfl M _
    rfl

theorem synonyms_eq : synonyms.ofCode [.prim true] = synonyms.ofCode [.prim false] :=
  (synonyms.project_eq_iff _ _).mpr fun _ h => h aliasLaw rfl

theorem resolved_request :
    (Specification.change resolve).map (synonyms.ofCode [.prim false]) = channelSpec.ofCode [.prim ()] :=
  rfl

theorem accepts_neutral : synonyms.Accepts neutral := by
  rintro φ rfl
  rfl

theorem synonyms_ne_skip : synonyms.ofCode [.prim true] ≠ synonyms.ofCode [] :=
  fun h => neutral_not_open ((synonyms.project_eq_iff _ _).mp h ⟨neutral⟩ accepts_neutral)

/-- A successful request must leave the store unchanged. The law excludes
faults but allows a handler that refuses to reply. -/
def guardLaw : Sentence publicSig := .le [.prim true] []

abbrev guarded : Specification finite := ⟨publicSig, {guardLaw}⟩

abbrev refusing : Model publicSig System.sig :=
  ⟨{ polling with spec := fun _ _ _ => False }, proxy.names⟩

private theorem no_reply (s : refusing.target.Store) (o : refusing.target.Reply) :
    ¬ (s, o) ∈ refusing.behavior finite [.prim true] := by
  rw [refusing.finite_iff_returns]
  exact not_returns_of_blocked
    ⟨(), s, _, tree_request (c := .start [.prim ()] s.stack s.world) rfl, fun ⟨_, h⟩ => h⟩

theorem accepts_refusing : guarded.Accepts refusing := by
  rintro φ rfl ⟨s, o⟩ hp
  exact (no_reply s o hp).elim

theorem guard_refines_skip : guarded.Refines (guarded.ofCode [.prim true]) (guarded.ofCode []) :=
  (guarded.refines_ofCode_iff _ _).mpr fun _ h => h guardLaw rfl

theorem skip_does_not_refine_guard :
    ¬ guarded.Refines (guarded.ofCode []) (guarded.ofCode [.prim true]) := by
  intro h
  have le := (guarded.refines_ofCode_iff _ _).mp h ⟨refusing⟩ accepts_refusing
  exact no_reply ⟨[], 0⟩ (.ok ⟨[], 0⟩) (le ⟨1, .halt .done⟩)

end Silmaril.Calculi.Forth.Institution.Examples
