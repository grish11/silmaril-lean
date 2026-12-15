module

public import Silmaril.Apps.Sqlar.MemberLoop

/-! Composition at the accepted write packet. Stops, interpreter completion
and stdout progress are host observations, outside the wire protocol. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.Extraction
open Formats.Sqlite.Sqlar OneDir

/-- Each reached loop either returns or stops at the indicated key.
Observations for phases after the first stop are ignored. -/
structure Stops where
  mkdir : Option (String × MkdirLoop.Progress) := none
  member : Option (String × MemberLoop.Fault) := none
  link : Option (String × OneLink.Progress) := none
  finalize : Option (String × Finalize) := none

inductive Outcome where
  | preflight
  | mkdir (key : String) (s : MkdirLoop.Progress)
  | member (key : String) (e : MemberLoop.Fault)
  | link (key : String) (s : OneLink.Progress)
  | finalize (key : String) (s : Finalize)
  | completion
  | output (bytes : Nat)
  | success

/-- Classify the earliest stop independently of the resulting nodes. -/
def first (free : Bool) (s : Stops) (reply : Option UInt32) (err : Option Nat) : Outcome :=
  if !free then .preflight else
  match s.mkdir, s.member, s.link, s.finalize with
  | some (k, e), _, _, _ => .mkdir k e
  | none, some (k, e), _, _ => .member k e
  | none, none, some (k, e), _ => .link k e
  | none, none, none, some (k, e) => .finalize k e
  | none, none, none, none =>
    if reply = some 0 then
      match err with | some n => .output n | none => .success
    else .completion

/-- Only the first reached stop needs a key in its actual schedule. -/
def Valid (old : Cache) (keys : List String) : Outcome → Prop
  | .mkdir k _ => k ∈ (phases old keys).mkdir
  | .member k e => k ∈ MemberLoop.order old keys ∧
      (isDir old k → e = .parentOpen ∨ e = .parentClose)
  | .link k _ => k ∈ LinkLoop.links old keys
  | .finalize k _ => k ∈ (phases old keys).finalize
  | _ => True

/-- Pass the returned VFS to the next loop. An error carries its partial
state straight to reporting, even on a stop after successful readback. -/
def state (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Stops) : Vfs :=
  match (MkdirLoop.run old fs reserved keys s.mkdir).bind (MemberLoop.run old keys s.member) with
  | .error w => w
  | .ok w =>
    let linked := LinkLoop.loop old s.link (LinkLoop.links old keys) w
    if s.link.isSome then linked else DirLoop.loop old s.finalize (phases old keys).finalize linked

def run (old : Cache) (fs : Vfs) (reserved : List String) (p : Plan) (s : Stops)
    (reply : Option UInt32) (err : Option Nat) : FlatFiles.Result :=
  FlatFiles.report (state old fs reserved (p.write.map Member.name) s) p reply err

def before (ks : List String) (k : String) : List String := ks.takeWhile (· != k)

/-- Exact prefix specification. No suffix or later phase contributes.
After all effects, even an output failure retains the functional install. -/
def expected (old : Cache) (fs : Vfs) (p : Plan) (outcome : Outcome) : FlatFiles.Result :=
  let keys := p.write.map Member.name
  let l := phases old keys
  match outcome with
  | .preflight => ⟨fs, .empty, 1⟩
  | .mkdir k s =>
    let w := (before l.mkdir k).foldl mkdir fs
    ⟨MkdirLoop.step w (k, s), .empty, 1⟩
  | .member k e =>
    let made := l.mkdir.foldl mkdir fs
    let w := (before (MemberLoop.order old keys) k).foldl (file old .installed) made
    ⟨file old e.progress w k, .empty, 1⟩
  | .link k s =>
    let w := LinkLoop.loop old none (before (LinkLoop.links old keys) k) (LinkLoop.prior old fs keys)
    ⟨OneLink.place old w k s, .empty, 1⟩
  | .finalize k s =>
    let w := (before l.finalize k).foldl (metadata old .installed) (MixedLink.pending fs p.write l)
    ⟨metadata old s w k, .empty, 1⟩
  | .completion => ⟨install fs p.write, .empty, 1⟩
  | .output n => ⟨install fs p.write, (stdout p).extract 0 n, 1⟩
  | .success => ⟨install fs p.write, stdout p, 0⟩

end Silmaril.Apps.Sqlar.Extraction
