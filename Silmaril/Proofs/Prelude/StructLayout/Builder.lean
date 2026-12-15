module

public import Silmaril.Prelude.StructLayout.Defs
public import Silmaril.Prelude.ABI.Filling.Thms
import Silmaril.Proofs.Prelude.StructLayout.Partition

namespace Silmaril.Proofs.Prelude.StructLayout

open Silmaril.StructLayout
open OffsetSet.Placement (Row)

variable {S : Type} {m : Mode} (L : Schema S m)

public theorem size_eq (f : Field S m) {s : S} {a : Blob} (h : f.Valid s a) :
    a.length = f.size (m.input s) := by
  cases m
  · exact f.measure.size_eq h
  · exact f.measure.size_eq h

public theorem geometry (x : m.Input S) :
    (L.planAt x).fields = L.fields.map (·.placement x) := by
  rw [Schema.planAt, ABI.Plan.fields_ofFn]
  change List.map ((fun f => f.placement x) ∘ L.fields.get) _ = _
  rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]

public theorem row_field {x : m.Input S} {i : L.Index} {r : Row}
    (h : (i, r) ∈ (L.planAt x).rows) : r.field = (L.field i).placement x := by
  have mem : (i, r.field) ∈ (L.planAt x).items := by
    rw [← ABI.Plan.rows_items]
    exact List.mem_map.mpr ⟨(i, r), h, rfl⟩
  obtain ⟨j, _, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, hfield⟩ := Prod.mk.inj eq
  exact hfield.symm

variable {α : Type} (p : ABI.Plan α) (t : Bool)

public theorem inl (a : α × Row) : Sum.inl a ∈ p.pieces t ↔ a ∈ p.rows := by
  rw [← p.pieces_fields t, List.mem_filterMap]
  simp [Sum.getLeft?]

public theorem inr (a : Span) : Sum.inr a ∈ p.pieces t ↔ a ∈ p.padding t := by
  rw [← p.pieces_padding t, List.mem_filterMap]
  simp [Sum.getRight?]

public theorem build (s : S) (data : L.Index → ByteArray) (pad : Span → ByteArray)
    (hd : ∀ i, (L.field i).Valid s (Blob.ofBytes (data i)))
    (hp : ∀ g ∈ (L.planFor s).padding L.tailPad, (pad g).size = g.length) :
    let b := L.assemble s data pad
    L.Valid s (Blob.ofBytes b) ∧
      (∀ i r, (i, r) ∈ (L.planFor s).rows → Blob.segment? r.span b = some (data i)) ∧
      (∀ g ∈ (L.planFor s).padding L.tailPad, Blob.segment? g b = some (pad g)) := by
  let p := L.planFor s
  let b := L.assemble s data pad
  let f : ABI.Piece L.Index → ByteArray := Sum.elim (fun x => data x.1) pad
  have hw : ∀ e ∈ p.pieces L.tailPad, (f e).size = e.span.length := by
    rintro (⟨i, r⟩ | g) he
    · have eq := row_field L ((inl p L.tailPad _).mp he)
      exact (Blob.length_ofBytes _).symm.trans
        ((size_eq _ (hd i)).trans (congrArg OffsetSet.Placement.Field.size eq.symm))
    · exact hp g ((inr p L.tailPad _).mp he)
  obtain ⟨len, cut⟩ := assemble p L.tailPad f hw
  have fields : ∀ i r, (i, r) ∈ p.rows → Blob.segment? r.span b = some (data i) :=
    fun i r h => cut _ ((inl _ _ _).mpr h)
  refine ⟨⟨(Blob.length_ofBytes _).trans len, ?_⟩, fields,
    fun g h => cut _ ((inr _ _ _).mpr h)⟩
  intro i r h
  refine ⟨Blob.ofBytes (data i), ?_, hd i⟩
  simpa only [Blob.segment, Blob.out_ofBytes] using fields i r h

end Silmaril.Proofs.Prelude.StructLayout
