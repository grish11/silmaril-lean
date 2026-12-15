module

public import Silmaril.Prelude.ABI.Filling.Defs

public section

namespace Silmaril.Proofs.Prelude.ABI.Filling

open Silmaril.ABI Silmaril.OffsetSet

theorem label_spec {α : Type _} (ps : List Placement.Piece) (xs : List α)
    (h : (ps.filterMap Sum.getLeft?).length = xs.length) :
    let tagged := Piece.label ps xs h
    tagged.map Piece.erase = ps ∧
    tagged.filterMap Sum.getLeft? = xs.zip (ps.filterMap Sum.getLeft?) ∧
    tagged.filterMap Sum.getRight? = ps.filterMap Sum.getRight? := by
  induction ps generalizing xs with
  | nil => simp [Piece.label]
  | cons p ps ih =>
    cases p with
    | inr s => simpa [Piece.label, Piece.erase, List.filterMap_cons, Sum.getLeft?, Sum.getRight?] using ih xs h
    | inl r =>
      cases xs with
      | nil => simp [Sum.getLeft?] at h
      | cons x xs => simpa [Piece.label, Piece.erase, List.filterMap_cons, Sum.getLeft?, Sum.getRight?] using ih xs (Nat.succ.inj h)

end Silmaril.Proofs.Prelude.ABI.Filling
