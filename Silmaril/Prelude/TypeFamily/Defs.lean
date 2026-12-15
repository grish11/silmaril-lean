module

public import Init.Data.List.Basic

/-! # Codes for a family of sorts -/

@[expose] public section
namespace Silmaril

universe u i j k

/-- A decoding is independent of storage. In particular it may return propositions. -/
structure TypeFamily (ι : Type i) where
  El : ι → Sort u

namespace TypeFamily

variable {ι : Type i} {κ : Type j} {τ : Type k} (F : TypeFamily.{u} ι)

/-- Attach the interpretation to a code before using it as a sort. The same
code vocabulary can have different interpretations in the same scope. -/
structure Code (F : TypeFamily.{u} ι) where
  id : ι

instance : CoeSort F.Code (Sort u) := ⟨fun c => F.El c.id⟩

abbrev code (x : ι) : F.Code := ⟨x⟩

abbrev reindex (f : κ → ι) : TypeFamily κ := ⟨fun x => F.El (f x)⟩

@[simp] theorem reindex_id : F.reindex id = F := rfl

theorem reindex_comp (f : κ → ι) (g : τ → κ) :
    (F.reindex f).reindex g = F.reindex (f ∘ g) := rfl

/-- Order and duplicate codes are retained. -/
abbrev ordered (xs : List ι) : TypeFamily (Fin xs.length) := F.reindex xs.get

end TypeFamily
end Silmaril
