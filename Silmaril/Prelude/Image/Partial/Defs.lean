module

public import Silmaril.Prelude.Image.Defs

/-! # Missing images and optional deterministic interpretations -/

@[expose] public section

namespace Silmaril

universe u v
variable {S : Type u} {V : Type v}

class NoImage (V : Type v) [Image V S] (s : S) : Prop where
  absent : ∀ v : V, ¬ IsImage s v

/-- A partial evaluator for the selected relation. An atomicity proof alone
need not give a computable evaluator. -/
class PartialCanon (V : Type v) (S : Type u) [Image V S] where
  value? : S → Option V
  spec : ∀ s v, IsImage s v ↔ value? s = some v

abbrev canon? (V : Type v) [Image V S] [PartialCanon V S] (s : S) : Option V :=
  PartialCanon.value? s

@[instance_reducible] def Image.ofPartial (f : S → Option V) : Image V S :=
  ⟨fun s v => f s = some v⟩

@[instance_reducible] def PartialCanon.ofFn (f : S → Option V) :
    @PartialCanon V S (Image.ofPartial f) :=
  @PartialCanon.mk V S (Image.ofPartial f) f (fun _ _ => Iff.rfl)

instance Canon.toPartialCanon [Image V S] [Canon V S] : PartialCanon V S where
  value? s := some (canon V s)
  spec s v := (Canon.spec s v).trans ⟨fun e => congrArg some e.symm, fun e => (Option.some.inj e).symm⟩

/-- Opt into missing-state semantics. This wrapper leaves existing interpretations
of `Option S` (including SQL NULL) untouched. -/
structure Image.Optional (S : Type u) where
  state : Option S

namespace Image.Optional

variable [Image V S]

instance : Image V (Optional S) where
  IsImage s v := match s.state with
    | some a => IsImage a v
    | none => False

instance : NoImage V (Optional.mk (none : Option S)) := ⟨fun _ h => h⟩

instance [PartialCanon V S] : PartialCanon V (Optional S) where
  value? s := s.state.bind (canon? V)
  spec s v := by
    cases s with | mk o => cases o with
      | none => exact ⟨False.elim, fun h => by cases h⟩
      | some a => exact PartialCanon.spec a v

end Image.Optional
end Silmaril
