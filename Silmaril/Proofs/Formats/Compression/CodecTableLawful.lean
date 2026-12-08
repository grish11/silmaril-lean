module

public import Silmaril.Formats.Compression.CodecTable.Lawful.Defs
public import Mathlib.Order.CompleteLatticeIntervals

public section

namespace Silmaril.Proofs.Formats.Compression.CodecTableLawful

open Silmaril.Formats.Compression.CodecTable
open Silmaril.Formats.Compression.CodecTable.Extension

theorem lawful_of_le {e f : Extension} (le : e ≤ f) (lawful : f.Lawful) : e.Lawful :=
  fun s p p' h h' => lawful s p p' (le s p h) (le s p' h')

theorem bot_lawful : (⊥ : Extension).Lawful := fun _ _ _ h => h.elim

theorem top_not_lawful : ¬ (⊤ : Extension).Lawful := by
  intro lawful
  have := lawful [] [] [0] trivial trivial
  simp at this

theorem inf_lawful_left {e : Extension} (f : Extension) (lawful : e.Lawful) : (e ⊓ f).Lawful :=
  lawful_of_le inf_le_left lawful

theorem inf_lawful_right (e : Extension) {f : Extension} (lawful : f.Lawful) : (e ⊓ f).Lawful :=
  lawful_of_le inf_le_right lawful

theorem sInf_lawful {S : Set Extension} {f : Extension} (mem : f ∈ S) (lawful : f.Lawful) :
    (sInf S).Lawful :=
  lawful_of_le (sInf_le mem) lawful

theorem compatible_of_upper {e f g : Extension} (eg : e ≤ g) (fg : f ≤ g) (lawful : g.Lawful) :
    e.Compatible f :=
  fun s p p' h h' => lawful s p p' (eg s p h) (fg s p' h')

theorem no_lawful_upper {e f : Extension} (conflict : ¬ e.Compatible f) :
    ¬ ∃ g : Extension, e ≤ g ∧ f ≤ g ∧ g.Lawful := by
  rintro ⟨g, eg, fg, lawful⟩
  exact conflict (compatible_of_upper eg fg lawful)

theorem sup_lawful_iff {e f : Extension} (le : e.Lawful) (lf : f.Lawful) :
    (e ⊔ f).Lawful ↔ e.Compatible f := by
  constructor
  · intro lawful
    exact compatible_of_upper le_sup_left le_sup_right lawful
  · intro compatible s p p' h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact le s p p' h h'
    · exact compatible s p p' h h'
    · exact (compatible s p' p h' h).symm
    · exact lf s p p' h h'

/-- Two lawful extensions with no lawful common upper bound. -/
theorem conflicting_lawful :
    Extension.Lawful (fun _ p => p = []) ∧ Extension.Lawful (fun _ p => p = [0]) ∧
      ¬ ∃ g : Extension, (fun _ p => p = [] : Extension) ≤ g ∧ (fun _ p => p = [0] : Extension) ≤ g ∧
        g.Lawful := by
  refine ⟨fun _ _ _ (h : _ = _) (h' : _ = _) => h.trans h'.symm,
    fun _ _ _ (h : _ = _) (h' : _ = _) => h.trans h'.symm, no_lawful_upper ?_⟩
  intro compatible
  have := compatible [] [] [0] rfl rfl
  simp at this

theorem sSup_lawful {S : Set Extension} (pairwise : ∀ e ∈ S, ∀ f ∈ S, e.Compatible f) :
    (sSup S).Lawful := by
  intro s p p' h h'
  simp only [sSup_apply, iSup_apply, iSup_Prop_eq, Subtype.exists, exists_prop] at h h'
  obtain ⟨e, he, h⟩ := h
  obtain ⟨f, hf, h'⟩ := h'
  exact pairwise e he f hf s p p' h h'

theorem lawful_below {B : Extension} (lawful : B.Lawful) (e : Set.Iic B) : e.1.Lawful :=
  lawful_of_le e.2 lawful

section Impl

variable {ε : Type}

theorem decodeSound_mono {decode : Impl ε} {e f : Extension} (sound : decode.DecodeSound e) (le : e ≤ f) :
    decode.DecodeSound f :=
  fun s p h => le s p (sound s p h)

theorem encodeSound_mono {encode : Impl ε} {e f : Extension} (sound : encode.EncodeSound e) (le : e ≤ f) :
    encode.EncodeSound f :=
  fun p s h => le s p (sound p s h)

theorem lossless {encode decode : Impl ε} {e : Extension} (lawful : e.Lawful)
    (encodeSound : encode.EncodeSound e) (decodeSound : decode.DecodeSound e)
    {plain plain' stored : List UInt8} (encoded : encode plain (.ok stored))
    (decoded : decode stored (.ok plain')) : plain' = plain :=
  lawful stored plain' plain (decodeSound stored plain' decoded) (encodeSound plain stored encoded)

theorem sound_complete_iff {decode : Impl ε} {e : Extension} (sound : decode.DecodeSound e)
    (complete : decode.DecodeComplete e) (stored plain : List UInt8) :
    decode stored (.ok plain) ↔ e stored plain :=
  ⟨sound stored plain, complete stored plain⟩

theorem ofFunction_deterministic (f : List UInt8 → Except ε (List UInt8)) :
    (Impl.ofFunction f).Deterministic :=
  fun _ _ _ h h' => h.symm.trans h'

theorem ofFunction_progress (f : List UInt8 → Except ε (List UInt8)) : (Impl.ofFunction f).Progress :=
  fun input => ⟨f input, rfl⟩

theorem ofWhole_sound_iff {run : Checker} {e : Extension} :
    (Impl.ofWhole run).DecodeSound e ↔ run.Sound e := by
  constructor
  · intro sound s p h
    exact sound s p (by simp [Impl.ofWhole, h])
  · intro sound s p h
    unfold Impl.ofWhole at h
    cases hr : run s with
    | none => simp [hr] at h
    | some out =>
      simp [hr] at h
      subst h
      exact sound s _ hr

theorem ofWhole_deterministic (run : Checker) : (Impl.ofWhole run).Deterministic := by
  intro s o o' h h'
  unfold Impl.ofWhole at h h'
  cases hr : run s <;> simp [hr] at h h' <;> rw [h, h']

end Impl

section Table

variable {Id : Type}

theorem table_lawful_of_le {t u : Table Id} (le : t.le u) (lawful : u.Lawful) : t.Lawful := by
  intro id e h
  obtain ⟨f, hf, ef⟩ := le id e h
  exact lawful_of_le ef (lawful id f hf)

theorem meet_lawful_left {t : Table Id} (u : Table Id) (lawful : t.Lawful) : (t.meet u).Lawful := by
  intro id g h
  simp only [Table.meet, Table.lookup] at h
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at h
  rename_i e f
  subst h
  exact lawful_of_le (fun _ _ x => x.1) (lawful id e ht)

theorem join_lawful {t u : Table Id} (lt : t.Lawful) (lu : u.Lawful)
    (compatible : ∀ id e f, t.lookup id = some e → u.lookup id = some f → e.Compatible f) :
    (t.join u).Lawful := by
  intro id g h
  simp only [Table.join, Table.lookup] at h
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at h
  · subst h; exact lu id _ hu
  · subst h; exact lt id _ ht
  · rename_i e f
    subst h
    exact (sup_lawful_iff (lt id e ht) (lu id f hu)).mpr (compatible id e f ht hu)

theorem fill_lawful {Id : Type} {P : PMap Id} (lawful : ∀ k e, P k = some e → e.Lawful) (k : Id) :
    (fill P k).Lawful := by
  unfold fill
  cases h : P k with
  | bot => exact bot_lawful
  | coe e => exact lawful k e h

end Table

end Silmaril.Proofs.Formats.Compression.CodecTableLawful
