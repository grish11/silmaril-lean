module

public import Silmaril.Prelude.PointerMeta.Shape
public import Silmaril.Prelude.PointerMeta.Thms

/-! # Transfer between typed positions and finite declaration indices -/

public section
namespace Silmaril.PointerMeta

open CReflect

variable (s : Slots) (fs : Fields s.count) (p : Info → Bool)

@[simp] theorem mem_positions (i : s.Index) :
    i ∈ positions s fs p ↔ p (fs.info (s.toFin i)) := by
  simp only [positions, List.mem_map, Fields.mem_indices]
  exact ⟨fun ⟨j, h, e⟩ => by rw [← e, s.to_from]; exact h,
    fun h => ⟨_, h, s.from_to i⟩⟩

theorem positions_ordered :
    (positions s fs p).Pairwise (fun i j => s.toFin i < s.toFin j) := by
  simp only [positions, List.pairwise_map, s.to_from]
  exact fs.indices_ordered p

theorem positions_nodup : (positions s fs p).Nodup :=
  (positions_ordered s fs p).imp fun h e => (Fin.ne_of_lt h) (congrArg s.toFin e)

variable (T : Type) [HasShape T] [c : Children T] [o : Overrides T]
variable (v : (shapeOf T).variants.Index) (i : ((shapeOf T).fields v).Index)

@[simp] theorem mem_select : i ∈ select T v p ↔ p (o.info v i) := by
  simp [select, fields, Slots.from_to]

@[simp] theorem mem_direct : i ∈ direct T v ↔ o.info v i = .direct := by simp [direct]
@[simp] theorem mem_indirect : i ∈ indirect T v ↔ o.info v i = .indirect := by simp [indirect]
@[simp] theorem mem_unknown : i ∈ unknown T v ↔ o.info v i = .unknown := by simp [unknown]
@[simp] theorem mem_either : i ∈ either T v ↔ i ∈ direct T v ∨ i ∈ indirect T v := by simp [either]

theorem known_eq (h : (c.child v i).info ≠ .unknown) :
    o.info v i = (c.child v i).info := (o.refines v i).eq_of_known h

theorem fields_free_iff : (fields T v).summary = .free ↔ ∀ j, o.info v j = .free := by
  rw [Fields.summary_free_iff]
  exact ⟨fun h j => by simpa [fields, Slots.from_to] using h (((shapeOf T).fields v).toFin j),
    fun h j => h _⟩

theorem variants_free_iff : (variants T).summary = .free ↔ ∀ w j, o.info w j = .free := by
  rw [Fields.summary_free_iff]; simp only [variants, fields_free_iff]
  exact ⟨fun h w => by rw [← (shapeOf T).variants.from_to w]; exact h _,
    fun h j => h _⟩

theorem fields_indirect_iff : (fields T v).summary = .indirect ↔ ∃ j, j ∈ either T v := by
  rw [Fields.summary_indirect_iff]
  simp only [either, select, positions, Fields.either, List.mem_map]
  exact ⟨fun ⟨j, h⟩ => ⟨_, j, h, rfl⟩, fun ⟨_, j, h, _⟩ => ⟨j, h⟩⟩

theorem variants_indirect_iff :
    (variants T).summary = .indirect ↔ ∃ w j, j ∈ either T w := by
  rw [Fields.summary_indirect_iff]
  simp only [Fields.mem_either, variants, Fields.summary_ne_direct, false_or, fields_indirect_iff]
  exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨w, h⟩ => ⟨(shapeOf T).variants.toFin w, by rw [Slots.from_to]; exact h⟩⟩

theorem stored_payloads_free (h : c.policy = .payloads) :
    stored T = .free ↔ ∀ w j, o.info w j = .free := by
  simpa [stored, h, Policy.summary] using variants_free_iff T

theorem stored_payloads_indirect (h : c.policy = .payloads) :
    stored T = .indirect ↔ ∃ w j, j ∈ either T w := by
  simpa [stored, h, Policy.summary] using variants_indirect_iff T

theorem Policy.tagged_free (tag x : Info) :
    (Policy.tagged tag).summary x = .free ↔ tag = .free ∧ x = .free := by
  cases tag <;> cases x <;> decide

theorem Policy.tagged_indirect (tag x : Info) :
    (Policy.tagged tag).summary x = .indirect ↔ tag.hasPointer ∨ x.hasPointer := by
  cases tag <;> cases x <;> decide

theorem stored_tagged_free (tag : Info) (h : c.policy = .tagged tag) :
    stored T = .free ↔ tag = .free ∧ ∀ w j, o.info w j = .free := by
  rw [stored, h, Policy.tagged_free, variants_free_iff]

theorem stored_tagged_indirect (tag : Info) (h : c.policy = .tagged tag) :
    stored T = .indirect ↔ tag.hasPointer ∨ ∃ w j, j ∈ either T w := by
  rw [stored, h, Policy.tagged_indirect]
  simp only [Info.hasPointer_iff, Fields.summary_ne_direct, false_or, variants_indirect_iff]

theorem stored_tagOnly (tag : Info) (h : c.policy = .tagOnly tag) : stored T = tag := by
  simp [stored, h, Policy.summary]

end Silmaril.PointerMeta
