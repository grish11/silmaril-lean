module

public import Silmaril.Prelude.Blob.Carriers.Defs

public section
namespace Silmaril.Proofs.Blob.Carriers

mutual
  theorem nLength (t : NBytes) : t.toList.length = t.byteMeasure := by
    cases t with
    | leaf p => exact NBytes.leafBytes_length p.1 p.2
    | branch cs _ _ => exact nsLength cs

  theorem nsLength (cs : List NBytes) :
      (NTree.toListChildren NBytes.leafBytes cs).length =
        NTree.measureList NBytes.byteLeafSize cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      rw [NTree.toListChildren, List.length_append, NTree.measureList]
      change t.toList.length + _ = t.byteMeasure + _
      rw [nLength, nsLength]
end

theorem framedLength {n : Nat} (t : FramedKBytes n) :
    (Blob.framedContents t).size = t.logicalLen := by
  have size (ps : List (KBytesPage n)) :
      (ps.map PageLike.toList).flatten.length = ps.length * n := by
    induction ps <;> simp_all [PageLike.length_toList, Nat.add_mul, Nat.add_comm]
  change ((t.pages.toList.map PageLike.toList).flatten.take t.logicalLen).length = _
  rw [List.length_take, size, ← KTokens.size_eq, Nat.min_eq_left t.logicalLen_le]

end Silmaril.Proofs.Blob.Carriers
