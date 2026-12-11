module

import Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
meta import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval

/-! Complete expected values for an ordinary archive, plus admission boundaries. -/

namespace Silmaril.Formats.Sqlite.Sqlar.Logical

private def single (r : Row) : Input :=
  { cmd := ⟨.extract, false, [], true, false, false⟩, archive := [r] }

-- Derive the expected tree directly from the rules, for both raw and compressed files.
example (l : Limits) (r : Row) (bytes : ByteArray) (bounds : Within l (single r))
    (admit : shape r) (content : Payload r.sz r.data (.file bytes)) :
    Spec l (single r) (.ok (.extracted [r.name]
      [(r.name, ⟨.file bytes, some (r.mode % 512), some r.mtime⟩)])) := by
  apply Spec.accepted (es := [⟨r, .file bytes⟩]) rfl bounds
  · simpa [single] using Reads.cons admit content .nil
  · simp [single]
  · rfl
  · apply Action.extract rfl _ rfl _ <;> simp [single, picks, safeLink, freshRoot, lookup]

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

private def input (q : Request) : Input :=
  { cmd := q, archive := [link, note, greeting, empty, dir], fs := base }

private def names := ["empty", "more/note", "post", "post/current", "post/greeting"]

private def installed : Filesystem := base ++ [
  ("empty", ⟨.file .empty, some 0o600, some 0⟩),
  ("more/note", ⟨.file "hi\n".toUTF8, some 0o644, some (-3)⟩),
  ("post", ⟨.directory, some 0o750, some 42⟩),
  ("post/current", ⟨.link "greeting", none, some 44⟩),
  ("post/greeting", ⟨.file hello, some 0o640, some 43⟩)]

#guard check supported (input (request .list)) (.ok (.listed [empty, note, dir, link, greeting]))
#guard check nativeListing (input (request .list ["post/*"])) (.ok (.listed [link, greeting]))
#guard check supported (input (request .list ["missing"])) (.ok (.listed []))
#guard check supported (input { request .list ["missing"] with shell := true }) (.error .badSelector)
#guard check supported (input { request .list ["post"] with shell := true, glob := false })
  (.ok (.listed [dir, link, greeting]))
#guard check supported (input (request .extract)) (.ok (.extracted names installed))
#guard lookup installed "more" == some ⟨.directory, some 0o700, none⟩
#guard !(check supported (input (request .extract)) (.ok (.extracted names base)))
#guard check supported (input (request .extract ["post/current"])) (.error .unsafeLink)
#guard check supported { input (request .extract) with fs := [("more/other", ⟨.file .empty, none, none⟩)] }
  (.error .occupied)
#guard check supported { input (request .extract) with reserved := ["post"] } (.error .occupied)
#guard check supported { input { request .extract with dryrun := true } with fs := installed }
  (.ok (.preview names))
#guard check supported (input { request .extract ["post/current"] with dryrun := true })
  (.error .unsafeLink)
#guard check supported (input (request .remove ["more/*"])) (.ok (.removed [note] [empty, dir, link, greeting]))
#guard check supported (input { request .remove ["empty"] with dryrun := true }) (.ok (.preview ["empty"]))
#guard check supported (input (request .remove)) (.error .badSelector)
#guard check supported (input (request .insert)) (.error .unsupported)

private def listing (rows : List Row) : Input := { cmd := request .list, archive := rows }

#guard check unlimited (listing [note, note]) (.error .conflict)
#guard check unlimited (listing [note, { empty with name := "more" }]) (.error .conflict)
#guard check unlimited (listing [{ note with name := "../out" }]) (.error .invalidMember)
#guard check unlimited (listing [{ note with data := .null }]) (.error .invalidMember)
#guard check unlimited (listing [{ note with sz := 2 }]) (.error .invalidMember)
#guard check unlimited (listing [{ greeting with sz := 47 }]) (.error .invalidMember)
#guard check unlimited (listing [{ greeting with data := .blob (packed.push 0) }]) (.error .invalidMember)
#guard check supported
  { cmd := request .list ["empty"], archive := [empty, { greeting with data := .blob .empty }] }
  (.error .invalidMember)
-- Equal length means raw even when the bytes happen to form a zlib stream.
#guard decode 17 (.blob packed) == some (.file packed)

private def cap (k : Resource) (n : Nat) : Limits := fun j => if j = k then some n else none
private def one := input (request .list ["empty"])

#guard check (cap .members 4) one (.error .limit)
#guard check (cap .decodedBytes 50) one (.error .limit)
#guard check (cap .decodedBytes 51) one (.ok (.listed [empty]))
#guard check (cap .packedBytes 16) one (.error .limit)
#guard check (cap .packedBytes 17) one (.ok (.listed [empty]))
#guard check (cap .depth 1) one (.error .limit)
#guard check (cap .pathBytes 1) (listing [{ empty with name := "é" }]) (.error .limit)

private def longName := String.ofList (List.replicate 256 'a')
private def longRow := { empty with name := longName }
#guard check supported (listing [longRow]) (.error .limit)
#guard check unlimited (listing [longRow]) (.ok (.listed [longRow]))
#guard check supported (listing [{ link with data := .text longName }])
  (.ok (.listed [{ link with data := .text longName }]))
#guard check supported { cmd := request .extract, archive := [{ link with data := .text longName }] }
  (.error .limit)

#print axioms eval_iff
#print axioms check_iff
#print axioms spec_relax
#print axioms eval_relax
#print axioms supported_member_iff

end
end Silmaril.Formats.Sqlite.Sqlar.Logical
