module

public import Silmaril.Prelude.ABI.Filling.Defs
public import Silmaril.Prelude.ABI.Placement.Thms
import Silmaril.Proofs.Prelude.ABI.Filling.Labels

/-! # Lossless projections to fields, padding and unlabelled geometry -/

public section

namespace Silmaril.ABI.Plan

open OffsetSet

variable {α : Type _} (p : Plan α) (tailPad : Bool)

@[simp] theorem rows_tags : p.rows.map Prod.fst = p.tags :=
  List.map_fst_zip (by simp [Placement.place_length])

@[simp] theorem rows_erase : p.rows.map Prod.snd = Placement.place p.fields :=
  List.map_snd_zip (by simp [Placement.place_length])

@[simp] theorem rows_items : p.rows.map (Prod.map id Placement.Row.field) = p.items :=
  Placement.placeLabelled_fields _

theorem rows_injective : Function.Injective (@rows α) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg mk (Placement.placeLabelled_injective h)

@[simp] theorem pieces_erase : (p.pieces tailPad).map Piece.erase = Placement.pieces p.fields tailPad :=
  (Proofs.Prelude.ABI.Filling.label_spec _ _ _).1

@[simp] theorem pieces_fields : (p.pieces tailPad).filterMap Sum.getLeft? = p.rows :=
  (Proofs.Prelude.ABI.Filling.label_spec _ _ _).2.1.trans
    (congrArg (List.zip p.tags) (Placement.pieces_fields _ _))

@[simp] theorem pieces_padding : (p.pieces tailPad).filterMap Sum.getRight? = p.padding tailPad :=
  (Proofs.Prelude.ABI.Filling.label_spec _ _ _).2.2

@[simp] theorem pieces_spans : (p.pieces tailPad).map Piece.span = p.filled tailPad := by
  change (p.pieces tailPad).map (Placement.Piece.span ∘ Piece.erase) = _
  rw [← List.map_map, pieces_erase]
  rfl

theorem pieces_injective : Function.Injective (fun p : Plan α => p.pieces tailPad) :=
  fun _ _ h => rows_injective (by simpa using congrArg (List.filterMap Sum.getLeft?) h)

end Silmaril.ABI.Plan
