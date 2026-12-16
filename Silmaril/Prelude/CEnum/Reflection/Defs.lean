module

public import Silmaril.Prelude.CEnum.Defs

/-! # Finite constructor order independent of C discriminant codes -/

@[expose] public section
namespace Silmaril.CEnum

universe u
variable {T : Type u} [CEnum T] [Ordinal T]

/-- Declaration-order index of the active constructor, discarding payloads. -/
def variant (x : T) : Fin (Ordinal.count T) := Ordinal.index (project x)

/-- Source values of a specific constructor. An arm can be empty or carry
arbitrary data, even when the stored discriminant has no fields. -/
abbrev Arm (T : Type u) [CEnum T] (t : Tag T) := {x : T // project x = t}

/-- A typed view that retains the entire source value. -/
def split (x : T) : Σ t : Tag T, Arm T t := ⟨project x, x, rfl⟩

/-- The declared integer code can be sparse, signed or out of order. -/
def codeAt (T : Type u) [CEnum T] [Ordinal T] (i : Fin (Ordinal.count T)) : Code T :=
  encode (Ordinal.tagAt i)

def nameAt (T : Type u) [CEnum T] [Ordinal T] (i : Fin (Ordinal.count T)) : String :=
  Ordinal.name (Ordinal.tagAt i)

/-- Unrecognized integers have no closed variant index. -/
def index? (T : Type u) [CEnum T] [Ordinal T] (c : Code T) : Option (Fin (Ordinal.count T)) :=
  (decode c).map Ordinal.index

end Silmaril.CEnum
