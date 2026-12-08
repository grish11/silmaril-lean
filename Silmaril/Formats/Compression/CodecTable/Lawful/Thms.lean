module

public import Silmaril.Formats.Compression.CodecTable.Lawful.Defs
public import Mathlib.Order.CompleteLatticeIntervals
import Silmaril.Proofs.Formats.Compression.CodecTableLawful

/-! Lawfulness against the relation lattice, relational implementation
validity, and table lawfulness. `Set.Iic B` carries Mathlib's complete
lattice; below a lawful `B` it is a complete lattice of lawful extensions. -/

public section

namespace Silmaril.Formats.Compression.CodecTable

open Silmaril.Formats.Compression.CodecTable.Extension

/-- Lawfulness is inherited downward. -/
theorem lawful_of_le {e f : Extension} (le : e ≤ f) (lawful : f.Lawful) : e.Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.lawful_of_le <;> assumption

/-- The empty extension is lawful. -/
theorem bot_lawful : (⊥ : Extension).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.bot_lawful

/-- The full relation is not lawful: there is no lawful top. -/
theorem top_not_lawful : ¬ (⊤ : Extension).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.top_not_lawful

/-- A meet is lawful when its left argument is. -/
theorem inf_lawful_left {e : Extension} (f : Extension) (lawful : e.Lawful) : (e ⊓ f).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.inf_lawful_left; assumption

/-- A meet is lawful when its right argument is. -/
theorem inf_lawful_right (e : Extension) {f : Extension} (lawful : f.Lawful) : (e ⊓ f).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.inf_lawful_right; assumption

/-- An arbitrary meet with a lawful member is lawful (the set is nonempty). -/
theorem sInf_lawful {S : Set Extension} {f : Extension} (mem : f ∈ S) (lawful : f.Lawful) :
    (sInf S).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.sInf_lawful <;> assumption

/-- Extensions with a lawful common upper bound are compatible. -/
theorem compatible_of_upper {e f g : Extension} (eg : e ≤ g) (fg : f ≤ g) (lawful : g.Lawful) :
    e.Compatible f := by
  apply Proofs.Formats.Compression.CodecTableLawful.compatible_of_upper <;> assumption

/-- Conflicting extensions have no lawful common upper bound. -/
theorem no_lawful_upper {e f : Extension} (conflict : ¬ e.Compatible f) :
    ¬ ∃ g : Extension, e ≤ g ∧ f ≤ g ∧ g.Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.no_lawful_upper; assumption

/-- A join of lawful extensions is lawful exactly when they are compatible. -/
theorem sup_lawful_iff {e f : Extension} (le : e.Lawful) (lf : f.Lawful) :
    (e ⊔ f).Lawful ↔ e.Compatible f := by
  apply Proofs.Formats.Compression.CodecTableLawful.sup_lawful_iff <;> assumption

/-- Two lawful extensions with no lawful common upper bound: lawful extensions do not form a lattice under inclusion. -/
theorem conflicting_lawful :
    Extension.Lawful (fun _ p => p = []) ∧ Extension.Lawful (fun _ p => p = [0]) ∧
      ¬ ∃ g : Extension, (fun _ p => p = [] : Extension) ≤ g ∧ (fun _ p => p = [0] : Extension) ≤ g ∧
        g.Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.conflicting_lawful

/-- A join of pairwise compatible lawful extensions is lawful. -/
theorem sSup_lawful {S : Set Extension} (pairwise : ∀ e ∈ S, ∀ f ∈ S, e.Compatible f) :
    (sSup S).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.sSup_lawful; assumption

/-- Below a lawful base, every element of the complete lattice `Set.Iic B` is lawful. -/
theorem lawful_below {B : Extension} (lawful : B.Lawful) (e : Set.Iic B) : e.1.Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.lawful_below; assumption

section Impl

variable {ε : Type}

/-- Decoder soundness is monotone in the extension. -/
theorem decodeSound_mono {decode : Impl ε} {e f : Extension} (sound : decode.DecodeSound e) (le : e ≤ f) :
    decode.DecodeSound f := by
  apply Proofs.Formats.Compression.CodecTableLawful.decodeSound_mono <;> assumption

/-- Encoder soundness is monotone in the extension. -/
theorem encodeSound_mono {encode : Impl ε} {e f : Extension} (sound : encode.EncodeSound e) (le : e ≤ f) :
    encode.EncodeSound f := by
  apply Proofs.Formats.Compression.CodecTableLawful.encodeSound_mono <;> assumption

/-- A sound encoder and a sound decoder for a lawful extension are lossless. -/
theorem lossless {encode decode : Impl ε} {e : Extension} (lawful : e.Lawful)
    (encodeSound : encode.EncodeSound e) (decodeSound : decode.DecodeSound e)
    {plain plain' stored : List UInt8} (encoded : encode plain (.ok stored))
    (decoded : decode stored (.ok plain')) : plain' = plain := by
  apply Proofs.Formats.Compression.CodecTableLawful.lossless <;> assumption

/-- A sound and complete decoder succeeds exactly on the extension. -/
theorem sound_complete_iff {decode : Impl ε} {e : Extension} (sound : decode.DecodeSound e)
    (complete : decode.DecodeComplete e) (stored plain : List UInt8) :
    decode stored (.ok plain) ↔ e stored plain := by
  apply Proofs.Formats.Compression.CodecTableLawful.sound_complete_iff <;> assumption

/-- Function adapters are deterministic. -/
theorem ofFunction_deterministic (f : List UInt8 → Except ε (List UInt8)) :
    (Impl.ofFunction f).Deterministic := by
  apply Proofs.Formats.Compression.CodecTableLawful.ofFunction_deterministic

/-- Function adapters always produce an outcome. -/
theorem ofFunction_progress (f : List UInt8 → Except ε (List UInt8)) : (Impl.ofFunction f).Progress := by
  apply Proofs.Formats.Compression.CodecTableLawful.ofFunction_progress

/-- Checker soundness is decoder soundness of the adapter. -/
theorem ofWhole_sound_iff {run : Checker} {e : Extension} :
    (Impl.ofWhole run).DecodeSound e ↔ run.Sound e := by
  apply Proofs.Formats.Compression.CodecTableLawful.ofWhole_sound_iff

/-- Checker adapters are deterministic. -/
theorem ofWhole_deterministic (run : Checker) : (Impl.ofWhole run).Deterministic := by
  apply Proofs.Formats.Compression.CodecTableLawful.ofWhole_deterministic

end Impl

section Table

variable {Id : Type}

/-- Table lawfulness is inherited downward. -/
theorem table_lawful_of_le {t u : Table Id} (le : t.le u) (lawful : u.Lawful) : t.Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.table_lawful_of_le <;> assumption

/-- A table meet is lawful when its left argument is. -/
theorem meet_lawful_left {t : Table Id} (u : Table Id) (lawful : t.Lawful) : (t.meet u).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.meet_lawful_left; assumption

/-- A table join is lawful when both tables are and their common bindings are compatible. -/
theorem join_lawful {t u : Table Id} (lt : t.Lawful) (lu : u.Lawful)
    (compatible : ∀ id e f, t.lookup id = some e → u.lookup id = some f → e.Compatible f) :
    (t.join u).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.join_lawful <;> assumption

/-- Bottom fill keeps lawfulness: missing names become the lawful bottom. -/
theorem fill_lawful {Id : Type} {P : PMap Id} (lawful : ∀ k e, P k = some e → e.Lawful) (k : Id) :
    (fill P k).Lawful := by
  apply Proofs.Formats.Compression.CodecTableLawful.fill_lawful; assumption

end Table

end Silmaril.Formats.Compression.CodecTable
