module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Fixture

/-! Original sibling chunks of a 348-byte PyArrow 26.0.1 file.
The proof leaves the footer uninterpreted. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapPage.V2Plain.Examples

def pairs : List Entry := [(Int32.minValue, some Int32.maxValue), (0, none), (Int32.minValue, none)]
def items : List Row :=
  [none, some [], some [(1, none)], some pairs, some [(Int32.maxValue, some Int32.minValue)]]

def key : Leaf := ⟨⟨4, 53⟩, ⟨24, 1, {}⟩, ⟨25, 5, ⟨7, 3⟩⟩⟩
def value : Leaf := ⟨⟨53, 90⟩, ⟨24, 1, {}⟩, ⟨13, 5, ⟨7, 3⟩⟩⟩

/-- False keeps the original bytes. True changes only byte 80 in the
value definition stream, exchanging the null and empty markers. -/
def source (swap : Bool) (tail : List UInt8) : Bytes := .ofList
  ([80, 65, 82, 49,
    21, 6, 21, 50, 21, 50, 92, 21, 14, 21, 4, 21, 10, 21, 0, 21, 6, 21, 4, 18, 28, 0, 0, 0,
    3, 48, 3, 164, 42, 1, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 255, 255, 255, 127,
    21, 6, 21, 26, 21, 26, 92, 21, 14, 21, 10, 21, 10, 21, 0, 21, 6, 21, 4, 18, 28, 0, 0, 0,
    3, 48, 3, if swap then 225 else 228, 58, 255, 255, 255, 127, 0, 0, 0, 128] ++ tail)

theorem witness (swap : Bool) (tail : List UInt8) :
    ∃ ks vs, Chunk .key (source swap tail) key ks ∧ Chunk .value (source swap tail) value vs ∧
      rows ks = items.map keys ∧
      rows vs = (if swap then some [] :: none :: (items.map values).drop 2 else items.map values) :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Fixture.witness swap tail

theorem original (tail : List UInt8) : readPair (source false tail) key value = .ok items := by
  obtain ⟨_, _, k, v, left, right⟩ := witness false tail
  exact (pair_iff k v).mpr ⟨left, right⟩

/-- The synthetic sibling is individually valid with the same counts. -/
theorem swapped (tail : List UInt8) : readPair (source true tail) key value = .error .alignment := by
  obtain ⟨_, _, k, v, left, right⟩ := witness true tail
  rw [shape_error k v, left, right]
  decide

theorem lookup_original : lookup Int32.minValue pairs = some none ∧ lookup 1 pairs = none := by
  decide +kernel

/-- Synthetic malformed key triples and unequal sibling cardinalities. -/
theorem refusals (k : Int32) :
    keySlot (0, 3, some k) = .error .levelPair ∧ keySlot (0, 2, none) = .error .levelPair ∧
      align [some [some k]] [some []] = none ∧ align [none] [] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Formats.Parquet.MapPage.V2Plain.Examples
