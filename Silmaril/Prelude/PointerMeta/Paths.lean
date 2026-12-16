module

public import Silmaril.Prelude.PointerMeta.ShapeThms
import Silmaril.Proofs.Prelude.PointerMeta.Paths

/-! # Declaration order and exact membership across stored alternatives -/

public section
namespace Silmaril.PointerMeta

open CReflect

variable (T : Type) [HasShape T] [c : Children T] [o : Overrides T]
variable (p : Info → Bool) (x : Path T)

@[simp] theorem mem_paths :
    x ∈ paths T p ↔ c.policy.storesPayload ∧ p (o.info x.1 x.2) :=
  Proofs.Prelude.PointerMeta.mem_paths T p x

theorem paths_ordered : (paths T p).Pairwise (Path.Before T) :=
  Proofs.Prelude.PointerMeta.ordered T p

theorem paths_nodup : (paths T p).Nodup :=
  (paths_ordered T p).imp fun h e => by cases e; simp [Path.Before] at h

@[simp] theorem mem_directPaths :
    x ∈ directPaths T ↔ c.policy.storesPayload ∧ o.info x.1 x.2 = .direct := by
  simp [directPaths]

@[simp] theorem mem_indirectPaths :
    x ∈ indirectPaths T ↔ c.policy.storesPayload ∧ o.info x.1 x.2 = .indirect := by
  simp [indirectPaths]

@[simp] theorem mem_eitherPaths :
    x ∈ eitherPaths T ↔ x ∈ directPaths T ∨ x ∈ indirectPaths T := by
  simp [eitherPaths, and_or_left]

@[simp] theorem mem_unknownPaths :
    x ∈ unknownPaths T ↔ c.policy.storesPayload ∧ o.info x.1 x.2 = .unknown := by
  simp [unknownPaths]

end Silmaril.PointerMeta
