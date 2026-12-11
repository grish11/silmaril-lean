module

import Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
meta import Silmaril.Formats.Sqlite.Sqlar.Logical.Indexed
meta import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval

/-! Complete expected values for an ordinary archive, plus admission boundaries. -/

namespace Silmaril.Formats.Sqlite.Sqlar.Logical

private def extractAll : Request := ⟨.extract, false, [], true, false, false⟩

private def single (r : Row) : Observations :=
  { archive := [r], vacant := [top r.name] }

-- An empty destination can witness these partial observations for any invocation length.
private theorem single_stable (steps : Nat) (r : Row) :
    Stable (facts (single r))
      (fun _ : Fin (steps + 1) => ⟨[r], fun _ => none, fun _ => false⟩) := by
  constructor <;> simp [observations_facts, single]

private def singleWorld (r : Row) : World :=
  (single r).world (stable_consistent (single_stable 0 r))

-- Derive a proposal from the semantic rules, for both raw and compressed files.
example (l : Limits) (r : Row) (bytes : ByteArray) (bounds : Within l extractAll (single r))
    (admit : shape r) (content : Payload r.sz r.data (.file bytes)) :
    Spec l extractAll (singleWorld r) (.ok (.extracted [r.name]
      [(r.name, ⟨.file bytes, some (r.mode % 512), some r.mtime⟩)])) := by
  apply Rules.accepted (a := (singleWorld r).has) (xs := [r]) (es := [⟨r, .file bytes⟩]) rfl rfl bounds
  · simpa using Reads.cons admit content .nil
  · simp
  · rfl
  · apply Action.extract rfl _ rfl _ _ <;>
      simp [singleWorld, Observations.world, single, extractAll, picks, safeLink,
        Facts.Occupied, observations_facts]

-- A second provider knows at most one vacant root and may have read only an archive prefix.
private structure Probe where
  rows : List Row
  complete : Bool
  vacant : Option String

private instance : Observer Probe where
  completeArchive? p := if p.complete then some p.rows else none
  present _ := []
  vacant p r := p.vacant == some r
  reserved _ _ := false

private theorem probe_lawful (r : Row) :
    Lawful (Probe.mk [r] true (some (top r.name))) (singleWorld r) := by
  intro f
  cases f <;> simp [singleWorld, Observations.world, single, facts, Observer.completeArchive?,
    Observer.present, Observer.vacant, Observer.reserved]
  exact eq_comm

example (l : Limits) (q : Request) (r : Row) :
    evalWith l q (Probe.mk [r] true (some (top r.name))) = eval l q (single r) :=
  swap_observer l q (probe_lawful r) (fun _ => Iff.rfl)

-- The larger world can know arbitrary additional nodes and reservations.
example (l : Limits) (q : Request) (r : Row) (w : World) (v : Value)
    (complete : w.has (.complete [r])) (clear : w.has (.vacant (top r.name)))
    (ok : evalWith l q (Probe.mk [r] true (some (top r.name))) = .ok v) :
    Spec l q w (.ok v) := by
  apply subobserver_sound _ ok
  intro f h
  have hf := (probe_lawful r f).mp h
  cases f <;> simp [singleWorld, Observations.world, single, observations_facts] at hf
  · subst_vars; exact complete
  · subst_vars; exact clear

-- A vacant root and a positive observation under it have no consistent union.
example (a b : World) (p : String) (n : Node)
    (free : a.has (.vacant (top p))) (found : b.has (.present p n)) :
    ¬(a.has.union b.has).Consistent :=
  fun h => h.vacant _ (.inl free) (.inr ⟨p, n, .inr found, rfl⟩)

-- Restricting an actual singleton snapshot discards known vacancy.
example (r : Row) :
    (facts (ArchiveOnly.mk (single r))).Subset (singleWorld r).has ∧
      ¬(singleWorld r).has.Subset (facts (ArchiveOnly.mk (single r))) :=
  archiveOnly_strict (single r) (r := top r.name) (by simp [observations_facts, single])

-- The profile's preflight guard makes the same input bound in the backend sufficient.
example : Backend.Correct (Capped.mk Reference.leanZlib 16384) nativeListing :=
  capped_correct (reference_correct nativeListing) _ (by simp [Fits, nativeListing])

-- Both replacements can be made together.
example {β : Type} [Backend β] (l : Limits) (q : Request) (o : Observations)
    (b : β) (ok : Backend.Correct b l) :
    evalUsing b l q (Indexed.ofSnapshot o) = .ok (eval l q o) := by
  rw [evalUsing_correct ok, indexed_eval (snapshot_adequate o)]

meta section

private def request (op : Op) (names : List String := []) : Request :=
  ⟨op, false, names, true, false, false⟩

private def dir : Row := ⟨"post", 0o40750, 42, 0, .null⟩
private def link : Row := ⟨"post/current", 0o120777, 44, -1, .text "greeting"⟩
private def note : Row := ⟨"more/note", 0o104644, -3, 3, .blob "hi\n".toUTF8⟩
private def empty : Row := ⟨"empty", 0o100600, 0, 0, .blob .empty⟩

-- Python zlib.compress(b"hello\n" * 8), one complete stream.
private def packed : ByteArray :=
  ⟨#[120, 156, 203, 72, 205, 201, 201, 231, 202, 32, 154, 4, 0, 166, 23, 16, 241]⟩

private def greeting : Row := ⟨"post/greeting", 0o100640, 43, 48, .blob packed⟩
private def hello : ByteArray := (String.join (List.replicate 8 "hello\n")).toUTF8

private def base : Filesystem := [("old", ⟨.directory, some 0o755, some 12⟩)]

private def obs : Observations :=
  { archive := [link, note, greeting, empty, dir] }

private def fresh : Observations :=
  { obs with present := base, vacant := ["more", "post", "empty"] }

-- A partial archive, a complete empty archive and a complete nonempty archive differ.
#guard checkWith supported (request .list) (Probe.mk [empty] false none)
  (.error .insufficientObservations)
#guard checkWith supported (request .list) (Probe.mk [] true none) (.ok (.listed []))
#guard checkWith supported (request .list) (Probe.mk [empty] true none) (.ok (.listed [empty]))
#guard checkWith supported (request .extract) (Probe.mk [empty] true none)
  (.error .insufficientObservations)
#guard checkWith supported (request .extract) (Probe.mk [empty] true (some "empty"))
  (.ok (.extracted ["empty"] [("empty", ⟨.file .empty, some 0o600, some 0⟩)]))

private def names := ["empty", "more/note", "post", "post/current", "post/greeting"]

private def writes : Filesystem := [
  ("empty", ⟨.file .empty, some 0o600, some 0⟩),
  ("more/note", ⟨.file "hi\n".toUTF8, some 0o644, some (-3)⟩),
  ("post", ⟨.directory, some 0o750, some 42⟩),
  ("post/current", ⟨.link "greeting", none, some 44⟩),
  ("post/greeting", ⟨.file hello, some 0o640, some 43⟩)]

#guard check supported (request .list) obs (.ok (.listed [empty, note, dir, link, greeting]))
#guard check nativeListing (request .list ["post/*"]) obs (.ok (.listed [link, greeting]))
#guard check supported (request .list ["missing"]) obs (.ok (.listed []))
#guard check supported { request .list ["missing"] with shell := true } obs (.error .badSelector)
#guard check supported { request .list ["post"] with shell := true, glob := false } obs
  (.ok (.listed [dir, link, greeting]))
#guard check supported (request .extract) fresh (.ok (.extracted names writes))
#guard lookupWrite writes "more" == some ⟨.directory, some 0o700, none⟩
#guard !(check supported (request .extract) fresh (.ok (.extracted names (base ++ writes))))
#guard check supported (request .extract ["post/current"]) obs (.error .unsafeLink)
#guard check supported (request .extract) obs (.error .insufficientObservations)
#guard check supported (request .extract) { obs with vacant := ["empty", "more"] }
  (.error .insufficientObservations)
-- Evidence for just the leaf cannot establish root freshness.
#guard check supported (request .extract ["more/note"]) { obs with vacant := ["more/note"] }
  (.error .insufficientObservations)
#guard check supported (request .extract ["empty"]) { obs with vacant := ["empty"] }
  (.ok (.extracted ["empty"] [("empty", ⟨.file .empty, some 0o600, some 0⟩)]))
#guard check supported (request .extract ["missing"]) obs (.ok (.extracted [] []))
-- A conflicting positive fact blocks execution even outside the stability assumption.
#guard check supported (request .extract) { fresh with present := [("more/other", ⟨.file .empty, none, none⟩)] }
  (.error .occupied)
#guard check supported (request .extract) { obs with reserved := ["post"] } (.error .occupied)
#guard check supported { request .extract with dryrun := true } obs (.ok (.preview names))
#guard check supported { request .extract ["post/current"] with dryrun := true } obs (.error .unsafeLink)
#guard check supported (request .remove ["more/*"]) obs (.ok (.removed [note] [empty, dir, link, greeting]))
#guard check supported { request .remove ["empty"] with dryrun := true } obs (.ok (.preview ["empty"]))
#guard check supported (request .remove) obs (.error .badSelector)
#guard check supported (request .insert) obs (.error .unsupported)

private def listAll := request .list

#guard check unlimited listAll { archive := [note, note] } (.error .conflict)
#guard check unlimited listAll { archive := [note, { empty with name := "more" }] } (.error .conflict)
#guard check unlimited listAll { archive := [{ note with name := "../out" }] } (.error .invalidMember)
#guard check unlimited listAll { archive := [{ note with data := .null }] } (.error .invalidMember)
#guard check unlimited listAll { archive := [{ note with sz := 2 }] } (.error .invalidMember)
#guard check unlimited listAll { archive := [{ greeting with sz := 47 }] } (.error .invalidMember)
#guard check unlimited listAll { archive := [{ greeting with data := .blob (packed.push 0) }] } (.error .invalidMember)
#guard check supported
  (request .list ["empty"]) { archive := [empty, { greeting with data := .blob .empty }] }
  (.error .invalidMember)
-- Equal length means raw even when the bytes happen to form a zlib stream.
#guard decode 17 (.blob packed) == some (.file packed)

private def cap (k : Resource) (n : Nat) : Limits := fun j => if j = k then some n else none
private def one := request .list ["empty"]

#guard check (cap .members 4) one obs (.error .limit)
#guard check (cap .decodedBytes 50) one obs (.error .limit)
#guard check (cap .decodedBytes 51) one obs (.ok (.listed [empty]))
#guard check (cap .packedBytes 16) one obs (.error .limit)
#guard check (cap .packedBytes 17) one obs (.ok (.listed [empty]))
#guard check (cap .depth 1) one obs (.error .limit)
#guard check (cap .pathBytes 1) listAll { archive := [{ empty with name := "é" }] } (.error .limit)

private def longName := String.ofList (List.replicate 256 'a')
private def longRow := { empty with name := longName }
#guard check supported listAll { archive := [longRow] } (.error .limit)
#guard check unlimited listAll { archive := [longRow] } (.ok (.listed [longRow]))
#guard check supported listAll { archive := [{ link with data := .text longName }] }
  (.ok (.listed [{ link with data := .text longName }]))
#guard check supported (request .extract) { archive := [{ link with data := .text longName }] }
  (.error .limit)

-- Indexed lookup with a certified count, no count, a hole and a certified empty archive.
private def slots : Indexed :=
  { completeCount? := some 2
    member? := fun j => if j = 0 then some note else if j = 1 then some empty else none }

#guard checkWith supported listAll slots (.ok (.listed [empty, note]))
#guard checkWith supported listAll { slots with completeCount? := none }
  (.error .insufficientObservations)
#guard checkWith supported one { slots with member? := fun j => if j = 1 then some empty else none }
  (.error .insufficientObservations)
#guard checkWith supported listAll { slots with completeCount? := some 0, member? := fun _ => none }
  (.ok (.listed []))
#guard checkWith supported listAll { slots with member? := fun _ => some empty } (.error .conflict)

private def indexed := Indexed.ofSnapshot fresh
#guard checkWith supported (request .extract) indexed (.ok (.extracted names writes))
#guard checkWith supported (request .extract) (ArchiveOnly.mk indexed) (.error .insufficientObservations)
#guard checkWith supported one (ArchiveOnly.mk indexed) (.ok (.listed [empty]))

-- The 17-byte zlib stream expands to 48 bytes. Refusal and profile rejection differ.
private def limited (k : Nat) := Capped.mk Reference.leanZlib k

#guard evalUsing Reference.leanZlib supported (request .extract) indexed = .ok (.ok (.extracted names writes))
#guard evalUsing (limited 17) supported (request .extract) indexed = .ok (.ok (.extracted names writes))
#guard evalUsing (limited 16) supported (request .extract) indexed = .error .limit
#guard evalUsing (limited 16) (cap .packedBytes 16) (request .extract) indexed = .ok (.error .limit)
-- Even unselected members must pass admission. Raw BLOBs never need inflation.
#guard evalUsing (limited 16) supported one indexed = .error .limit
#guard evalUsing (limited 0) supported listAll slots = .ok (.ok (.listed [empty, note]))
#guard evalUsing (limited 17) supported listAll (Indexed.ofSnapshot { archive := [{ greeting with sz := 47 }] }) =
  .ok (.error .invalidMember)

#print axioms indexed_complete
#print axioms indexed_facts
#print axioms indexed_evalUsing
#print axioms archiveOnly_strict
#print axioms reference_correct
#print axioms capped_correct
#print axioms evalUsing_sound
#print axioms evalUsing_subobserver
#print axioms evalUsing_preserves
#print axioms evalUsing_iff
#print axioms evalWith_iff
#print axioms checkWith_iff
#print axioms subobserver_sound
#print axioms success_mono
#print axioms spec_total
#print axioms deterministic
#print axioms swap_observer
#print axioms observations_facts
#print axioms Facts.compatible_iff
#print axioms archive_suffices
#print axioms extract_fresh
#print axioms eval_iff
#print axioms check_iff
#print axioms spec_relax
#print axioms eval_relax
#print axioms supported_member_iff

end
end Silmaril.Formats.Sqlite.Sqlar.Logical
