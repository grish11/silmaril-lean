module

public import Silmaril.Formats.Compression.Lossless.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Basic

open Silmaril.Formats.Compression.Lossless

variable {Id : Type}

theorem ext_le_refl (e : Extension) : e.le e := fun _ _ h => h

theorem ext_le_trans {e f g : Extension} (ef : e.le f) (fg : f.le g) : e.le g :=
  fun s p h => fg s p (ef s p h)

theorem le_refl (t : Table Id) : t.le t := fun _ e h => ⟨e, h, ext_le_refl e⟩

theorem le_trans {t u v : Table Id} (tu : t.le u) (uv : u.le v) : t.le v := by
  intro id e h
  obtain ⟨f, hf, ef⟩ := tu id e h
  obtain ⟨g, hg, fg⟩ := uv id f hf
  exact ⟨g, hg, ext_le_trans ef fg⟩

theorem bound_mono {t u : Table Id} (tu : t.le u) {id : Id} (bound : t.Bound id) : u.Bound id := by
  unfold Table.Bound at *
  cases h : t.lookup id with
  | none => simp [h] at bound
  | some e =>
    obtain ⟨f, hf, _⟩ := tu id e h
    simp [hf]

theorem interpret_mono {t u : Table Id} (tu : t.le u) (id : Id) :
    (t.interpret id).le (u.interpret id) := by
  intro s p h
  unfold Table.interpret at h ⊢
  cases ht : t.lookup id with
  | none => simp [ht, Extension.empty] at h
  | some e =>
    rw [ht] at h
    obtain ⟨f, hf, ef⟩ := tu id e ht
    rw [hf]
    exact ef s p h

theorem decodes_mono {t u : Table Id} (tu : t.le u) {id : Id} {s p : List UInt8}
    (h : t.Decodes id s p) : u.Decodes id s p := by
  obtain ⟨e, he, hd⟩ := h
  obtain ⟨f, hf, ef⟩ := tu id e he
  exact ⟨f, hf, ef s p hd⟩

theorem decodes_iff_interpret {t : Table Id} {id : Id} {s p : List UInt8} :
    t.Decodes id s p ↔ t.interpret id s p := by
  unfold Table.Decodes Table.interpret
  cases h : t.lookup id with
  | none => simp [Extension.empty]
  | some e => simp

theorem missing_not_decodes {t : Table Id} {id : Id} (missing : t.lookup id = none)
    (s p : List UInt8) : ¬ t.Decodes id s p := by
  rintro ⟨e, he, _⟩
  rw [missing] at he
  cases he

theorem encodable_mono {t u : Table Id} (tu : t.le u) {id : Id} {n : Nat}
    (h : t.EncodableUpTo id n) : u.EncodableUpTo id n := by
  intro plain len
  obtain ⟨stored, hd⟩ := h plain len
  exact ⟨stored, decodes_mono tu hd⟩

theorem encodable_antitone {t : Table Id} {id : Id} {m n : Nat} (mn : m ≤ n)
    (h : t.EncodableUpTo id n) : t.EncodableUpTo id m :=
  fun plain len => h plain (Nat.le_trans len mn)

theorem decodes_join_iff {t u : Table Id} {id : Id} {s p : List UInt8} :
    (t.join u).Decodes id s p ↔ t.Decodes id s p ∨ u.Decodes id s p := by
  unfold Table.Decodes Table.join Table.lookup
  cases ht : t.bindings id <;> cases hu : u.bindings id <;>
    simp [ht, hu, Extension.union]

theorem decodes_meet_iff {t u : Table Id} {id : Id} {s p : List UInt8} :
    (t.meet u).Decodes id s p ↔ t.Decodes id s p ∧ u.Decodes id s p := by
  unfold Table.Decodes Table.meet Table.lookup
  cases ht : t.bindings id <;> cases hu : u.bindings id <;>
    simp [ht, hu, Extension.inter]

theorem le_join_left (t u : Table Id) : t.le (t.join u) := by
  intro id e he
  unfold Table.lookup at he
  cases hu : u.bindings id with
  | none => exact ⟨e, by simp [Table.join, Table.lookup, he, hu], ext_le_refl e⟩
  | some f => exact ⟨e.union f, by simp [Table.join, Table.lookup, he, hu], fun _ _ h => .inl h⟩

theorem le_join_right (t u : Table Id) : u.le (t.join u) := by
  intro id f hf
  unfold Table.lookup at hf
  cases ht : t.bindings id with
  | none => exact ⟨f, by simp [Table.join, Table.lookup, hf, ht], ext_le_refl f⟩
  | some e => exact ⟨e.union f, by simp [Table.join, Table.lookup, hf, ht], fun _ _ h => .inr h⟩

theorem join_le {t u v : Table Id} (tv : t.le v) (uv : u.le v) : (t.join u).le v := by
  intro id g hg
  unfold Table.join Table.lookup at hg
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at hg
  · subst hg; exact uv id _ hu
  · subst hg; exact tv id _ ht
  · rename_i e f
    subst hg
    obtain ⟨g, hg, eg⟩ := tv id e ht
    obtain ⟨g', hg', fg⟩ := uv id f hu
    rw [hg] at hg'
    cases hg'
    exact ⟨g, hg, fun s p h => h.elim (eg s p) (fg s p)⟩

theorem meet_le_left (t u : Table Id) : (t.meet u).le t := by
  intro id g hg
  unfold Table.meet Table.lookup at hg
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at hg
  rename_i e f
  subst hg
  exact ⟨e, ht, fun _ _ h => h.1⟩

theorem meet_le_right (t u : Table Id) : (t.meet u).le u := by
  intro id g hg
  unfold Table.meet Table.lookup at hg
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at hg
  rename_i e f
  subst hg
  exact ⟨f, hu, fun _ _ h => h.2⟩

theorem le_meet {t u v : Table Id} (vt : v.le t) (vu : v.le u) : v.le (t.meet u) := by
  intro id g hg
  obtain ⟨e, he, ge⟩ := vt id g hg
  obtain ⟨f, hf, gf⟩ := vu id g hg
  exact ⟨e.inter f, by simp [Table.meet, Table.lookup] at he hf ⊢; simp [he, hf],
    fun s p h => ⟨ge s p h, gf s p h⟩⟩

theorem inter_deterministic_left {e : Extension} (f : Extension) (det : e.Deterministic) :
    (e.inter f).Deterministic :=
  fun s p p' h h' => det s p p' h.1 h'.1

theorem meet_deterministic {t u : Table Id}
    (det : ∀ id e, t.lookup id = some e → e.Deterministic) :
    ∀ id g, (t.meet u).lookup id = some g → g.Deterministic := by
  intro id g hg
  unfold Table.meet Table.lookup at hg
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at hg
  rename_i e f
  subst hg
  exact inter_deterministic_left f (det id e ht)

/-- A union of two deterministic extensions need not be deterministic. -/
theorem union_not_deterministic :
    ¬ (Extension.union (fun _ p => p = []) (fun _ p => p = [0])).Deterministic := by
  intro det
  have := det [] [] [0] (.inl rfl) (.inr rfl)
  simp at this

theorem checker_sound_mono {run : Checker} {e f : Extension} (sound : run.Sound e) (ef : e.le f) :
    run.Sound f :=
  fun s p h => ef s p (sound s p h)

theorem checker_decodes {t : Table Id} {id : Id} {e : Extension} {run : Checker}
    (bound : t.lookup id = some e) (sound : run.Sound e) {s p : List UInt8} (ran : run s = some p) :
    t.Decodes id s p :=
  ⟨e, bound, sound s p ran⟩

end Silmaril.Proofs.Formats.Compression.Lossless.Basic
