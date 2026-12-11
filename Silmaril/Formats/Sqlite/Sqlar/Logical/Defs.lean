module

public import Silmaril.Formats.Sqlite.Sqlar.Defs

/-! Values and primitive observations for logical SQLAR commands.
See [the contract](../../../../../docs/projects/databases/sqlar-logical.md). -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

deriving instance DecidableEq for Node

/-- A finite tree of proposed writes. Omitted proper ancestors denote private directories. -/
abbrev Filesystem := List (String × Node)

def lookupWrite (fs : Filesystem) (name : String) : Option Node :=
  match fs.find? (fun p => p.1 == name) with
  | some p => some p.2
  | none => if fs.any (fun p => p.1.startsWith (name ++ "/"))
      then some ⟨.directory, some 448, none⟩ else none

/-- A complete logical archive and partial evidence about the initial filesystem.
A vacant root is explicitly absent and unreserved. Omission conveys no information. -/
structure Observations where
  archive : List Row
  present : List (String × Node) := []
  vacant : List String := []
  reserved : List String := []

def top (name : String) : String := (name.splitOn "/").headD ""

/-- A logical input view at one instant, used only to state the validity assumption. -/
structure View where
  archive : List Row
  fs : Vfs
  reserved : String → Bool

/-- Each supplied fact holds throughout a nonempty invocation. The root closure
condition lets a single negative lookup cover the whole subtree. -/
structure Stable {steps : Nat} (o : Observations) (v : Fin (steps + 1) → View) : Prop where
  archive : ∀ t, (v t).archive = o.archive
  present : ∀ t p n, (p, n) ∈ o.present → (v t).fs p = some n
  vacant : ∀ t r, r ∈ o.vacant → (v t).fs r = none ∧ (v t).reserved r = false
  reserved : ∀ t r, r ∈ o.reserved → (v t).reserved r = true
  roots : ∀ t p, (v t).fs (top p) = none → (v t).fs p = none

/-- These proposals never modify the input view. Rows retain all five SQL values. -/
inductive Value where
  | listed (rows : List Row)
  | extracted (names : List String) (writes : Filesystem)
  | removed (deleted remaining : List Row)
  | preview (names : List String)
  deriving DecidableEq

inductive Error where
  | unsupported
  | limit
  | invalidMember
  | conflict
  | badSelector
  | unsafeLink
  | occupied
  | insufficientObservations
  deriving DecidableEq, Repr

/-- Host failures belong outside this pure result. -/
abbrev Result := Except Error Value

structure Entry where
  row : Row
  content : Content

def Entry.pathNode (e : Entry) : String × Node :=
  let perms := match e.content with
    | .link _ => none
    | _ => some (e.row.mode % 512)
  (e.row.name, ⟨e.content, perms, some e.row.mtime⟩)

def byName (r s : Row) : Bool := r.name ≤ s.name

/-- Path syntax without resource bounds. -/
def safePath (s : String) : Bool :=
  (s.splitOn "/").all fun p =>
    !p.isEmpty && p != "." && p != ".." && !p.contains '\\' && !p.contains ':' && printable p

def shape (r : Row) : Bool :=
  safePath r.name && -(2^63) ≤ r.mtime && r.mtime < 2^63 &&
  match r.data with
  | .null => r.mode / 4096 == 4 && r.sz == 0
  | .text t => r.mode / 4096 == 10 && r.sz == -1 && !t.isEmpty && printable t
  | .blob _ => r.mode / 4096 == 8 && 0 ≤ r.sz && r.sz < 2^63

def coexist (r s : Row) : Bool :=
  r.name != s.name &&
  (r.data == .null || !s.name.startsWith (r.name ++ "/")) &&
  (s.data == .null || !r.name.startsWith (s.name ++ "/"))

def selectorsValid (q : Request) (o : Observations) : Bool :=
  (q.op != .remove || !q.names.isEmpty) &&
  q.names.all fun p =>
    safePath p && (!q.shell || o.archive.any fun r => direct q p r.name)

/-- Includes the shell's byte-counted prefix rule on text. -/
def picks (q : Request) (r : Row) : Bool :=
  q.names.isEmpty || q.names.any fun p =>
    direct q p r.name || (q.shell &&
      direct q (p ++ "/") (r.name.take (p.utf8ByteSize + 1)).toString)

def safeLink (chosen : List Entry) (e : Entry) : Bool :=
  match e.content with
  | .link t => safePath t && chosen.any fun f =>
      f.row.mode / 4096 == 8 && f.row.name == targetName e.row.name t
  | _ => true

/-- Positive evidence anywhere under a root blocks extraction there. -/
def occupiedRoot (o : Observations) (e : Entry) : Bool :=
  let r := top e.row.name
  o.reserved.contains r || o.present.any (fun p => top p.1 == r)

inductive Resource where
  | members | decodedBytes | packedBytes | pathBytes | depth | componentBytes
  deriving DecidableEq, Repr

/-- Inclusive caps. `none` means no specification-level bound on this resource. -/
abbrev Limits := Resource → Option Nat

def unlimited : Limits := fun _ => none

/-- Logical admission limits of the existing adapter-backed SQLAR operations. -/
def supported : Limits
  | .members => some 1024
  | .decodedBytes => some 16777216
  | .packedBytes => none
  | .pathBytes => some 4095
  | .depth => some 64
  | .componentBytes => some 255

/-- The additional per-compressed-BLOB guard of the native listing projection. -/
def nativeListing : Limits
  | .packedBytes => some 16384
  | k => supported k

def Fits (l : Limits) (k : Resource) (n : Nat) : Prop :=
  (l k).all (n ≤ ·) = true
  deriving Decidable

def Relaxes (small large : Limits) : Prop :=
  ∀ k n, Fits small k n → Fits large k n

def PathFits (l : Limits) (s : String) : Prop :=
  Fits l .pathBytes s.utf8ByteSize ∧ Fits l .depth (s.splitOn "/").length ∧
  ∀ p ∈ s.splitOn "/", Fits l .componentBytes p.utf8ByteSize
  deriving Decidable

/-- Unselected links are text. Only installed or previewed targets are paths. -/
def PayloadFits (l : Limits) (q : Request) (r : Row) : Prop :=
  match r.data with
  | .null => True
  | .text t => Fits l .pathBytes t.utf8ByteSize ∧
      (q.op = .extract → picks q r → PathFits l t)
  | .blob b => b.size < r.sz.toNat → Fits l .packedBytes b.size

instance (l : Limits) (q : Request) (r : Row) : Decidable (PayloadFits l q r) := by
  unfold PayloadFits
  split <;> infer_instance

/-- Charge every declared positive size before inflation, including unselected members. -/
def Within (l : Limits) (q : Request) (o : Observations) : Prop :=
  Fits l .members o.archive.length ∧
  Fits l .decodedBytes (o.archive.map fun r => r.sz.toNat).sum ∧
  (∀ p ∈ q.names, PathFits l p) ∧
  ∀ r ∈ o.archive, PathFits l r.name ∧ PayloadFits l q r
  deriving Decidable

end Silmaril.Formats.Sqlite.Sqlar.Logical
