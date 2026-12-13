module

public import Silmaril.Apps.Sqlar.Receipt
import Silmaril.Proofs.Apps.Sqlar.Extraction
import Silmaril.Proofs.Apps.Sqlar.Parents

public section
namespace Silmaril.Proofs.Apps.Sqlar.Receipt
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.Receipt
open Silmaril.Apps.Sqlar.Extraction (Stops first)

theorem check_iff (rows : Array String) (vs : List Visit) (wire : ByteArray) :
    check rows vs wire ↔ wire.size = extent vs ∧ wire.extract 0 4 = "SXI1".toUTF8 ∧
      wire[wire.size - 1]? = some 0 ∧
      ∀ i v, vs[i]? = some v → visit? rows wire i = some v := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    and_assoc, Prod.forall, List.mk_mem_zipIdx_iff_getElem?]
  grind

private theorem distinct_bound (xs : List String) : xs.eraseDups.length ≤ xs.length :=
  (Parents.dedup xs).length_le_of_subset (fun _ h => List.mem_eraseDups.mp h)

private theorem directory_bound (old : Cache) (ms : Archive) :
    ((ms.map Member.name).flatMap fun k =>
      OneDir.parents (k.splitOn "/") ++ if OneDir.isDir old k then [k] else []).length ≤
      64 * ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have depth : (m.name.splitOn "/").length ≤ 64 := by
      have rel := m.valid.1
      simp only [relative, Bool.and_eq_true, decide_eq_true_eq] at rel
      exact rel.1.2
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have sz : (OneDir.parents (m.name.splitOn "/")).length = (m.name.splitOn "/").length - 1 := by
      simp [OneDir.parents]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem extent_bound (old : Cache) (ms : Archive) :
    extent (schedule old (ms.map Member.name)) ≤ 5 + 268 * ms.length := by
  let ks := ms.map Member.name
  let l := OneDir.phases old ks
  have n : ks.length = ms.length := List.length_map ..
  have top : l.top.length ≤ ks.length := by
    unfold l OneDir.phases
    exact (distinct_bound _).trans_eq (List.length_map ..)
  have mk : l.mkdir.length ≤ 64 * ms.length := by
    simp only [l, OneDir.phases, List.length_mergeSort]
    exact (distinct_bound _).trans (directory_bound old ms)
  have once : l.mkdir.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Parents.dedup _)
  have fin : l.finalize.length ≤ ks.length := by
    change (l.mkdir.filter ks.contains).reverse.length ≤ _
    rw [List.length_reverse]
    apply List.Nodup.length_le_of_subset (once.filter _)
    intro k hk
    exact List.contains_iff_mem.mp (List.mem_filter.mp hk).2
  have both := (List.filter_append_perm (FlatFiles.linkKey old) ks).length_eq
  rw [List.length_append] at both
  change extent (schedule old ks) ≤ _
  simp only [extent, schedule, List.length_append, List.length_map, List.length_mergeSort,
    MemberLoop.order, LinkLoop.links]
  unfold l at top mk fin
  omega

theorem gate_iff (frames : List Frames.Frame) (p : Plan) (wire : ByteArray)
    (child : Option UInt32) :
    gate frames p wire child = some 0 ↔ child = some 0 ∧
      (p.write = [] ∨ check (names frames) (schedule (Frames.cache frames) (p.write.map Member.name)) wire) := by
  unfold gate
  split <;> simp_all [and_comm]

private theorem returned_all {rows : Array String} {vs : List Visit} {wire : ByteArray}
    (ok : check rows vs wire) {fs : Vfs} {reserved : List String} {s : Stops}
    (honest : Honest rows wire fs reserved s) :
    ∀ v ∈ vs, Returned fs reserved s v := by
  intro v hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  exact honest i v (((check_iff rows vs wire).mp ok).2.2.2 i v hi)

private theorem no_stop (old : Cache) (keys : List String) (fs : Vfs) (reserved : List String)
    (s : Stops) (err : Option Nat)
    (all : ∀ v ∈ schedule old keys, Returned fs reserved s v) :
    let free := FlatFiles.free fs reserved (OneDir.phases old keys).top
    Extraction.Valid old keys (first free s (some 0) err) → free ∧ s = {} := by
  intro free valid
  have pass : free := by
    apply List.all_eq_true.mpr
    intro k hk
    exact all (.preflight, k) (by simp [schedule, hk])
  refine ⟨pass, ?_⟩
  obtain ⟨mk, mem, ln, fin⟩ := s
  cases mk with
  | some x =>
    obtain ⟨k, e⟩ := x
    simp [first, pass, Extraction.Valid] at valid
    exact False.elim (all (.mkdir, k) (by simp [schedule, valid]) rfl)
  | none =>
    cases mem with
    | some x =>
      obtain ⟨k, e⟩ := x
      simp [first, pass, Extraction.Valid] at valid
      exact False.elim (all (.member, k) (by simp [schedule, valid.1]) rfl)
    | none =>
      cases ln with
      | some x =>
        obtain ⟨k, e⟩ := x
        simp [first, pass, Extraction.Valid] at valid
        exact False.elim (all (.link, k) (by simp [schedule, valid]) rfl)
      | none =>
        cases fin with
        | some x =>
          obtain ⟨k, e⟩ := x
          simp [first, pass, Extraction.Valid] at valid
          exact False.elim (all (.finalize, k) (by simp [schedule, valid]) rfl)
        | none => rfl

theorem replay {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name)
    (fs : Vfs) (reserved : List String) (s : Extraction.Stops)
    (wire : ByteArray) (child : Option UInt32) (err : Option Nat) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    let free := FlatFiles.free fs reserved (OneDir.phases old keys).top
    let reply := gate frames p wire child
    let outcome := Extraction.first free s reply err
    let r := Extraction.run old fs reserved p s reply err
    (free → Fresh fs p.write) → Extraction.Valid old keys outcome →
    (reply = some 0 → ¬p.write.isEmpty → Honest (names frames) wire fs reserved s) →
    (reply = some 0 → child = some 0 ∧ free ∧ s = {}) ∧
    r = Extraction.expected old fs p outcome ∧ (r.status = 0 ↔ outcome = .success) := by
  intro old keys free reply outcome r fresh valid honest
  have auth (zero : reply = some 0) : child = some 0 ∧ free ∧ s = {} := by
    obtain ⟨exit, checked⟩ := (gate_iff frames p wire child).mp zero
    have pass : ∀ v ∈ schedule old keys, Returned fs reserved s v := by
      by_cases empty : p.write = []
      · simp [keys, empty, schedule, OneDir.phases, MemberLoop.order, LinkLoop.links]
      · exact returned_all (checked.resolve_left empty) (honest zero (by simpa using empty))
    exact ⟨exit, no_stop old keys fs reserved s err pass (by simpa [outcome, zero] using valid)⟩
  have result := Extraction.replay args dec adm hp op live paths fs reserved s reply err
    fresh valid (fun zero => (auth zero).2)
  exact ⟨auth, result.2.2⟩

end Silmaril.Proofs.Apps.Sqlar.Receipt
