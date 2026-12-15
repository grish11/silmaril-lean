module

public import Silmaril.Apps.Sqlar.Extraction

/-! One bounded success record for a nonempty extraction. The initial
snapshot supplies the dictionary. No size is taken from the reply. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.Receipt
open Formats.Sqlite.Sqlar

inductive Phase where
  | preflight | mkdir | member | link | finalize
  deriving DecidableEq

abbrev Visit := Phase × String

/-- Only the preflight set is sorted for transmission. The other keys
are in actual visit order, including directory-only member visits. -/
def schedule (old : Cache) (keys : List String) : List Visit :=
  let l := OneDir.phases old keys
  l.top.mergeSort.map (Phase.preflight, ·) ++
    l.mkdir.map (Phase.mkdir, ·) ++
    (MemberLoop.order old keys).map (Phase.member, ·) ++
    (LinkLoop.links old keys).map (Phase.link, ·) ++
    l.finalize.map (Phase.finalize, ·)

def names (frames : List Frames.Frame) : Array String :=
  (frames.map Frames.Frame.name).toArray

def extent (visits : List Visit) : Nat := 5 + 4 * visits.length

/-- Tag, zero-based big-endian snapshot index, component count.
Zero means the entire name. A positive count denotes a proper parent. -/
def visit? (rows : Array String) (wire : ByteArray) (i : Nat) : Option Visit := do
  let pos := 4 + 4 * i
  let tag ← wire[pos]?
  let phase ← match tag.toNat with
    | 1 => some Phase.preflight
    | 2 => some Phase.mkdir
    | 3 => some Phase.member
    | 4 => some Phase.link
    | 5 => some Phase.finalize
    | _ => none
  let hi ← wire[pos + 1]?
  let lo ← wire[pos + 2]?
  let name ← rows[256 * hi.toNat + lo.toNat]?
  let depth ← wire[pos + 3]?
  if depth == 0 then return (phase, name)
  let parts := name.splitOn "/"
  guard (tag.toNat ≤ 2 ∧ depth.toNat < parts.length)
  return (phase, String.intercalate "/" (parts.take depth.toNat))

/-- Exact extent, version, terminal byte and every visit. The caller
also requires pipe EOF and successful child exit. -/
def check (rows : Array String) (visits : List Visit) (wire : ByteArray) : Bool :=
  wire.size == extent visits && wire.extract 0 4 == "SXI1".toUTF8 &&
    wire[wire.size - 1]? == some 0 &&
    visits.zipIdx.all fun (v, i) => decide (visit? rows wire i = some v)

/-- Model of the driver's receipt guard followed by EOF and wait. A
missing reply includes transport errors and trailing bytes. -/
def gate (frames : List Frames.Frame) (p : Plan) (wire : ByteArray)
    (reply : Option UInt32) : Option UInt32 :=
  if p.write.isEmpty then reply
  else if check (names frames) (schedule (Frames.cache frames) (p.write.map Member.name)) wire
    then reply else none

/-- At each reported key the check passed or the iteration returned,
including all its closes. A complete node alone does not imply return. -/
def Returned (fs : Vfs) (reserved : List String) (s : Extraction.Stops) : Visit → Prop
  | (.preflight, k) => (fs k).isNone && !reserved.contains k
  | (.mkdir, k) => s.mkdir.map Prod.fst ≠ some k
  | (.member, k) => s.member.map Prod.fst ≠ some k
  | (.link, k) => s.link.map Prod.fst ≠ some k
  | (.finalize, k) => s.finalize.map Prod.fst ≠ some k

/-- Local host premise only for a record used to authorize output. -/
def Honest (rows : Array String) (wire : ByteArray) (fs : Vfs) (reserved : List String)
    (s : Extraction.Stops) : Prop :=
  ∀ i v, visit? rows wire i = some v → Returned fs reserved s v

end Silmaril.Apps.Sqlar.Receipt
