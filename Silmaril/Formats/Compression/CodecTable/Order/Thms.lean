module

public import Silmaril.Formats.Compression.CodecTable.Order.Defs
public import Mathlib.Order.GaloisConnection.Defs
import Silmaril.Proofs.Formats.Compression.CodecTableOrder

/-! The order layer of codec tables: extension, family and partial-map
lattices, the fixed-support fiber embedding, and the bottom-fill adjunctions. -/

public section

namespace Silmaril.Formats.Compression.CodecTable

variable {K : Type}

/-- Extension inclusion is the lattice order. -/
theorem ext_le_iff {e f : Extension} : e.le f ↔ e ≤ f := by
  apply Proofs.Formats.Compression.CodecTableOrder.ext_le_iff

/-- Union is the lattice join. -/
theorem union_eq_sup (e f : Extension) : e.union f = e ⊔ f := by
  apply Proofs.Formats.Compression.CodecTableOrder.union_eq_sup

/-- Intersection is the lattice meet. -/
theorem inter_eq_inf (e f : Extension) : e.inter f = e ⊓ f := by
  apply Proofs.Formats.Compression.CodecTableOrder.inter_eq_inf

/-- The empty extension is bottom. -/
theorem empty_eq_bot : Extension.empty = ⊥ := by
  apply Proofs.Formats.Compression.CodecTableOrder.empty_eq_bot

/-- The `Option` order on extensions: missing is below everything, and present compares extensions. -/
theorem withBot_le_iff (a b : WithBot Extension) :
    a ≤ b ↔ ∀ e, a = some e → ∃ f, b = some f ∧ e ≤ f := by
  apply Proofs.Formats.Compression.CodecTableOrder.withBot_le_iff

/-- Table inclusion is the pointwise `WithBot` order of the partial maps. -/
theorem table_le_iff {t u : Table K} : t.le u ↔ t.toPMap ≤ u.toPMap := by
  apply Proofs.Formats.Compression.CodecTableOrder.table_le_iff

/-- Table join is the pointwise join (support union). -/
theorem toPMap_join (t u : Table K) : (t.join u).toPMap = t.toPMap ⊔ u.toPMap := by
  apply Proofs.Formats.Compression.CodecTableOrder.toPMap_join

/-- Table meet is the pointwise meet (support intersection). -/
theorem toPMap_meet (t u : Table K) : (t.meet u).toPMap = t.toPMap ⊓ u.toPMap := by
  apply Proofs.Formats.Compression.CodecTableOrder.toPMap_meet

/-- Missing is strictly below present-but-empty. -/
theorem missing_lt_empty : (⊥ : WithBot Extension) < ((⊥ : Extension) : WithBot Extension) := by
  apply Proofs.Formats.Compression.CodecTableOrder.missing_lt_empty

/-- Finite tables have no top when the name type is infinite. -/
theorem no_top (infinite : ∀ l : List K, ∃ k, k ∉ l) : ¬ ∃ top : Table K, ∀ t : Table K, t.le top := by
  apply Proofs.Formats.Compression.CodecTableOrder.no_top; assumption

section Register

variable {S : Type} [DecidableEq K] {emb : S → K} {elems : List S}

/-- Registering binds every listed name to its extension. -/
theorem lookup_register (injective : Function.Injective emb) {s : S} (mem : s ∈ elems)
    (F : Family S) : (register emb elems F).lookup (emb s) = some (F s) := by
  apply Proofs.Formats.Compression.CodecTableOrder.lookup_register <;> assumption

/-- Registering preserves joins. -/
theorem register_toPMap_join (F G : Family S) :
    ((register emb elems F).join (register emb elems G)).toPMap = (register emb elems (F ⊔ G)).toPMap := by
  apply Proofs.Formats.Compression.CodecTableOrder.register_toPMap_join

/-- Registering preserves meets. -/
theorem register_toPMap_meet (F G : Family S) :
    ((register emb elems F).meet (register emb elems G)).toPMap = (register emb elems (F ⊓ G)).toPMap := by
  apply Proofs.Formats.Compression.CodecTableOrder.register_toPMap_meet

/-- Registering is an order embedding of the fixed-support fiber. -/
theorem register_le_iff (injective : Function.Injective emb) (complete : ∀ s, s ∈ elems)
    {F G : Family S} : (register emb elems F).le (register emb elems G) ↔ F ≤ G := by
  apply Proofs.Formats.Compression.CodecTableOrder.register_le_iff <;> assumption

/-- Registering keeps explicit bottoms bound (not missing). -/
theorem register_bottom_bound (injective : Function.Injective emb) {s : S} (mem : s ∈ elems)
    {F : Family S} (bottom : F s = ⊥) :
    (register emb elems F).lookup (emb s) = some ⊥ := by
  apply Proofs.Formats.Compression.CodecTableOrder.register_bottom_bound <;> assumption

end Register

/-- Bottom fill is left adjoint to `fullyPresent`. -/
theorem fill_le_iff {P : PMap K} {t : Family K} : fill P ≤ t ↔ P ≤ fullyPresent t := by
  apply Proofs.Formats.Compression.CodecTableOrder.fill_le_iff

/-- `fill ⊣ fullyPresent`. -/
theorem gc_fill_fullyPresent : GaloisConnection (fill (K := K)) fullyPresent :=
  Proofs.Formats.Compression.CodecTableOrder.gc_fill_fullyPresent

/-- `pruneBottom` is left adjoint to bottom fill. -/
theorem pruneBottom_le_iff {t : Family K} {P : PMap K} : pruneBottom t ≤ P ↔ t ≤ fill P := by
  apply Proofs.Formats.Compression.CodecTableOrder.pruneBottom_le_iff

/-- `pruneBottom ⊣ fill`. -/
theorem gc_pruneBottom_fill : GaloisConnection (pruneBottom (K := K)) fill :=
  Proofs.Formats.Compression.CodecTableOrder.gc_pruneBottom_fill

/-- `fullyPresent` is a section of `fill`. -/
theorem fill_fullyPresent (t : Family K) : fill (fullyPresent t) = t := by
  apply Proofs.Formats.Compression.CodecTableOrder.fill_fullyPresent

/-- `pruneBottom` is a section of `fill`. -/
theorem fill_pruneBottom (t : Family K) : fill (pruneBottom t) = t := by
  apply Proofs.Formats.Compression.CodecTableOrder.fill_pruneBottom

/-- `fullyPresent` is an order embedding. -/
theorem fullyPresent_le_iff {t u : Family K} : fullyPresent t ≤ fullyPresent u ↔ t ≤ u := by
  apply Proofs.Formats.Compression.CodecTableOrder.fullyPresent_le_iff

/-- Bottom fill identifies missing with present-but-empty. -/
theorem fill_identifies_bottom :
    fill (fun _ : K => (⊥ : WithBot Extension)) = fill (fun _ : K => ((⊥ : Extension) : WithBot Extension)) := by
  apply Proofs.Formats.Compression.CodecTableOrder.fill_identifies_bottom

/-- …whereas the partial maps differ. -/
theorem missing_ne_empty (k : K) :
    (fun _ : K => (⊥ : WithBot Extension)) k ≠ (fun _ : K => ((⊥ : Extension) : WithBot Extension)) k := by
  apply Proofs.Formats.Compression.CodecTableOrder.missing_ne_empty <;> assumption

/-- The finite-support restriction of `pruneBottom ⊣ fill`. -/
theorem table_pruneBottom_le_iff {t : Family K} {support : List K} {finite : FiniteNonbottom t support}
    {P : Table K} : (Table.pruneBottom t support finite).le P ↔ t ≤ fill P.toPMap := by
  apply Proofs.Formats.Compression.CodecTableOrder.table_pruneBottom_le_iff



end Silmaril.Formats.Compression.CodecTable
