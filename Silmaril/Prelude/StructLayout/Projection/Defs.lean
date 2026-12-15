module

public import Silmaril.Prelude.StructLayout.Defs
public import Silmaril.Prelude.ABI.Filling.Thms

/-! # Certified named projections at finite ordinal positions -/

@[expose] public section

namespace Silmaril.StructLayout

variable {S T : Type} {m : Mode}

namespace Schema

variable (L : Schema S m) (x : m.Input S)

theorem row_tags : (L.planAt x).rows.map Prod.fst = List.finRange L.fields.length := by
  rw [ABI.Plan.rows_tags, planAt, ABI.Plan.tags_ofFn]

theorem rows_length : (L.planAt x).rows.length = L.fields.length := by
  simpa only [List.length_map, List.length_finRange] using congrArg List.length (L.row_tags x)

def row (i : L.Index) : OffsetSet.Placement.Row :=
  ((L.planAt x).rows[i.val]'(by rw [rows_length]; exact i.isLt)).2

def span (s : S) (i : L.Index) : Span := (L.row (m.input s) i).span

/-- Keep the original field slices, including nested padding. -/
def repad (s : S) (b : ByteArray) (pad : Span → ByteArray) : ByteArray :=
  Blob.concatBytes (((L.planFor s).pieces L.tailPad).map
    (Sum.elim (fun x => b.extract x.2.span.start x.2.span.stop) pad))

end Schema

/-- A typed accessor to one position. Both the getter and its interpretation agree
with the stored descriptor, even when the encoding is lossy. -/
structure Getter (L : Schema S m) (get : S → T) [Blob.Image T] [Representative T] where
  index : L.Index
  get_eq : HEq (L.field index).get get
  valid_iff : ∀ s b, (L.field index).Valid s b ↔ Blob.IsImage (get s) b
  encode_eq : ∀ s, (L.field index).encode s = Representative.encode (get s)

def Schema.getter (L : Schema S m) (i : L.Index) :
    @Getter _ _ _ L (L.field i).get (L.field i).image (L.field i).repr :=
  @Getter.mk _ _ _ L _ (L.field i).image (L.field i).repr i HEq.rfl
    (fun _ _ => Iff.rfl) (fun _ => rfl)

namespace Getter

variable {L : Schema S m} {get : S → T} [Blob.Image T] [Representative T]

def span (g : Getter L get) (s : S) : Span := L.span s g.index
def fixedSpan {L : Static S} (g : Getter L get) : Span := (L.row () g.index).span

/-- Slice at the given geometry, then apply the selected decoder.
For static layouts the geometry input is unit. -/
def decode? (g : Getter L get) (x : m.Input S) (c : Blob.Codec T) [Blob.Decoder c]
    (b : ByteArray) : Option T :=
  (Blob.segment? (L.row x g.index).span b).bind (Blob.Decoder.decode? c)

end Getter
end Silmaril.StructLayout
