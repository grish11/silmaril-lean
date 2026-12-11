module

import Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
meta import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval

/-! Complete expected values for an ordinary archive, plus admission boundaries. -/

namespace Silmaril.Formats.Sqlite.Sqlar.Logical

private def extractAll : Request := ⟨.extract, false, [], true, false, false⟩

private def single (r : Row) : Observations :=
  { archive := [r], vacant := [top r.name] }

-- An empty destination can witness these partial observations for any invocation length.
example (steps : Nat) (r : Row) :
    Stable (single r) (fun _ : Fin (steps + 1) => ⟨[r], fun _ => none, fun _ => false⟩) := by
  constructor <;> simp [single]

-- Derive the expected tree directly from the rules, for both raw and compressed files.
example (l : Limits) (r : Row) (bytes : ByteArray) (bounds : Within l extractAll (single r))
    (admit : shape r) (content : Payload r.sz r.data (.file bytes)) :
    Spec l extractAll (single r) (.ok (.extracted [r.name]
      [(r.name, ⟨.file bytes, some (r.mode % 512), some r.mtime⟩)])) := by
  apply Spec.accepted (es := [⟨r, .file bytes⟩]) rfl bounds
  · simpa [single] using Reads.cons admit content .nil
  · simp [single]
  · rfl
  · apply Action.extract rfl _ rfl _ _ <;> simp [single, extractAll, picks, safeLink, occupiedRoot]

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

#print axioms archive_suffices
#print axioms extract_fresh
#print axioms eval_iff
#print axioms check_iff
#print axioms spec_relax
#print axioms eval_relax
#print axioms supported_member_iff

end
end Silmaril.Formats.Sqlite.Sqlar.Logical
