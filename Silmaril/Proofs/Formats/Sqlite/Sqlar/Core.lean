module

public import Silmaril.Formats.Sqlite.Sqlar.Plan

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar
open Silmaril.Formats.Sqlite.Sqlar

theorem file_unique {b c d : ByteArray} (h : fileData b d) (k : fileData c d)
    (len : b.size = c.size) : b = c := by
  rcases h with rfl | ⟨hb, db⟩ <;> rcases k with rfl | ⟨hc, dc⟩
  · rfl
  · omega
  · omega
  · exact Option.some.inj (db.symm.trans dc)

theorem content_unique {r : Row} {b c : Content}
    (h : Valid r b) (k : Valid r c) : b = c := by
  have hb := h.2.2.2
  have hc := k.2.2.2
  cases b <;> cases c <;> simp only [represents] at hb hc
  all_goals try omega
  · cases hd : r.data <;> simp only [hd, and_false] at hb hc
    exact congrArg Content.file (file_unique hb.2.2 hc.2.2 (by omega))
  · rfl
  · exact congrArg Content.link (Data.text.inj (hb.2.2.1.symm.trans hc.2.2.1))

theorem plan_iff (q : Request) (a disk : Archive) (p : Plan) :
    plan q a disk = .ok p ↔
      Tree a ∧ Tree disk ∧ selectorsOK q a ∧ Tree ((edits q a disk).apply a) ∧
      (extracted q a).all (installable (extracted q a)) ∧
      p = (if q.dryrun then preview q (proposal q a disk) else proposal q a disk) := by
  unfold plan
  simp only [show (proposal q a disk).edit = edits q a disk from rfl,
    show (proposal q a disk).write = extracted q a from rfl]
  grind

theorem plan_safe {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) :
    Tree (p.edit.apply a) ∧
      ∀ m ∈ p.write, q.op = .extract ∧ m ∈ a ∧ selected q m ∧ installable p.write m := by
  obtain ⟨ha, _, _, he, hw, rfl⟩ := (plan_iff ..).mp h
  split
  · have eq : a.filter (fun _ => true) = a := List.filter_eq_self.mpr (by simp)
    simpa [preview, Edit.apply, Edit.keeps, eq] using ha
  · refine ⟨he, ?_⟩
    intro m hm
    change m ∈ extracted q a at hm
    have ht := List.all_eq_true.mp hw m hm
    unfold extracted at hm
    split at hm
    · exact ⟨by assumption, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2, ht⟩
    · simp at hm

theorem kept (e : Edit) (a : Archive) (m : Member) (h : e.keeps m.name) :
    m ∈ e.apply a ↔ m ∈ a := by
  have hn : m ∉ e.put := by
    intro hm
    have : e.put.any (fun n => n.name == m.name) := List.any_eq_true.mpr ⟨m, hm, by simp⟩
    simp [Edit.keeps, this] at h
  simp [Edit.apply, h, hn]

end Silmaril.Proofs.Formats.Sqlite.Sqlar
