module

import Silmaril.Machine.X86.SqliteVarint.Certificate.Variants
meta import Silmaril.Machine.X86.SqliteVarint.Certificate.Variants

open Silmaril Silmaril.X86.SqliteVarint Certificate
open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint VexGhidra

def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)

def seed (a b : Option UInt8) : Codec.State :=
  { bytes := ((witness.bytes.set! 16 a).set! 17 b).push (some 0xcd)
    events := #[⟨.store, .buffer, 24, 1, 7⟩] }

def ram (s : Codec.State) : Process.Memory := Id.run do
  let mut bytes : Process.ByteMemory := {}
  for i in [:s.bytes.size] do
    if let some b := s.bytes[i]! then bytes := bytes.insert i b.toBitVec
  return ⟨regions, bytes⟩

/-- Run the supplied operations and separately decode the immutable x86 image.
Check every byte and event, keeping the stack pop out of the IR tape. -/
def compareCall (cs : List Codec.Instr) (c : Short.Call) (s : Codec.State) : IO Unit := do
  let (e, x) ← match c with
    | .put x => pure (Codec.Entry.put, x)
    | .get => pure (.get, 0)
    | _ => throw (IO.userError "expected codec call")
  let .ok (n, t) := Codec.invoke cs e layout x s 16 | throw (IO.userError "candidate failed")
  let some (fs, z) := X86.SqliteVarint.execute c (ram s) | throw (IO.userError "native failed")
  let bytes := (Array.range s.bytes.size).map fun i =>
    (z.memory.bytes.get? i).map fun b => b.toNat.toUInt8
  let delta := t.events.toList.drop s.events.size
  require "codec observation"
    (n == returned c z.core && z.core.rip == 4096 && z.core.read .rsp == 80 &&
     t.base == s.base && z.memory.regions == regions && bytes == t.bytes &&
     t.events.toList == s.events.toList ++ delta && fs.flatMap effects == delta.map Access.data ++ [.pop])

def edges : List UInt64 :=
  [0, 1, (UInt64.size - 1).toUInt64] ++ (List.range 9).flatMap fun i =>
    let x := (128 ^ (i+1) : Nat).toUInt64
    [x-1, x, x+1]

def compareLength (ls : List Varint.Instr) : IO Unit := do
  for x in edges do
    let some (fs, z) := X86.SqliteVarint.execute (.length x) (stack 0x1234)
      | throw (IO.userError "native length")
    require "length observation" (accesses fs == [⟨.load, 8, 8, false⟩] &&
      z.core.rip == 0x1234 && z.core.read .rsp == 16 &&
      (runGhidraLength ls 32 x ()).toOption == some (eax z.core, ()))

def controls : IO Unit := do
  let ls := Variants.length 0
  let cs := Variants.codec 0
  let lc := Variants.lengthCert 0
  let cc := Variants.codecCert 0
  -- Only the claimed image lists are edited. Never execute changed x86 bytes.
  require "padding" (!Length.check (lengthImage.set 26 0x67) ls lc &&
                     !CodecIR.check (codecImage.set 257 0) cs cc)
  require "certificate length" (!Length.check lengthImage ls lc.tail &&
                                !CodecIR.check codecImage cs (cc ++ [Rule.mk 0 false]))
  require "bad displacement" (!Length.check lengthImage ls (Variants.lengthCert 1))
  require "missing rewrite" (!CodecIR.check codecImage cs (cc.set 57 ⟨1, false⟩))
  let shift := ls.map fun i => if i.pc == 0 then
    {i with ops := .binary .INT_AND (.u 0x6e800 4) (.k 4 6) (.k 4 63) :: i.ops.tail} else i
  let jump := ls.set 6 ⟨23, 2, [.unary .BOOL_NEGATE (.u 0x12888 1) .ZF, .CBRANCH 25 (.u 0x12888 1)]⟩
  for (prog, x, good, bad) in [(shift, 64, 1, 2), (jump, 16384, 3, 2)] do
    require "wrong shift or back-edge" (!Length.check lengthImage prog lc &&
      (runGhidraLength ls 32 x ()).toOption == some (good, ()) &&
      (runGhidraLength prog 32 x ()).toOption == some (bad, ()))
  let broken := ls.map fun i => if i.pc == 32 then {i with ops := i.ops.tail} else i
  require "incomplete RET" (!Length.check lengthImage broken lc &&
    (runGhidraLength broken 32 0 ()).toOption.isNone)
  -- Split a return into a fallthrough and an extra return at a synthetic PC.
  -- Redirect the zero-input branch to that extra packet, which raw execution accepts.
  let splitRet := (ls.set 2 ⟨9, 2, [.CBRANCH 33 .ZF]⟩).set 9 ⟨32, 1, []⟩ ++ [⟨33, 1, ops25⟩]
  require "split RET" (!Length.check lengthImage splitRet (lc ++ [Rule.mk 0 false]) &&
    (runGhidraLength splitRet 32 0 ()).toOption == some (1, ()))
  -- Supply the correct rule for the new operator even on the bad literal.
  let newCert := cc.set (cs.findIdx (·.pc == 251)) ⟨0, true⟩
  let count := fun v => cs.map fun i => if i.pc == 251 then
    {i with ops := [.binary .INT_OR .RAX (.k 8 v) (.k 8 v)]} else i
  let s := seed none none
  require "count admission" (CodecIR.check codecImage (count 1) newCert &&
    (Codec.validate (count 2)).isOk && !CodecIR.check codecImage (count 2) newCert)
  let .ok (a, u) := Codec.invoke (count 1) .put layout 0 s 16 | throw (IO.userError "count 1")
  let .ok (b, v) := Codec.invoke (count 2) .put layout 0 s 16 | throw (IO.userError "count 2")
  require "wrong count" (a == 1 && b == 2 && u == v)
  -- A useful false negative. This equivalent constant expression is outside the rule set.
  let add := cs.map fun i => if i.pc == 251 then
    {i with ops := [.binary .INT_ADD .RAX (.k 8 1) (.k 8 0)]} else i
  require "unsupported addition" ((Codec.validate add).isOk && !CodecIR.check codecImage add cc &&
    (Codec.invoke add .put layout 0 s 16).toOption == some (a, u))
  -- Move the first store after the second. Both packets now use the
  -- displacement and COPY rule certified at the destination.
  let r := Rule.mk 1 true
  let reorder := cs.map fun i =>
    if i.pc == 226 then {i with ops := []}
    else if i.pc == 233 then {i with ops := (CodecIR.edit r i).ops ++ (Variants.store 0).ops}
    else i
  let cert := cs.map fun i => if i.pc == 233 then r else {}
  require "order admission" ((Codec.validate reorder).isOk && !CodecIR.check codecImage reorder cert)
  let .ok (a, u) := Codec.invoke cs .put layout 128 s 16 | throw (IO.userError "original stores")
  let .ok (b, v) := Codec.invoke reorder .put layout 128 s 16 | throw (IO.userError "moved stores")
  let delta := u.events.toList.drop s.events.size
  require "wrong order" (a == 2 && a == b && u.bytes == v.bytes && u.base == v.base &&
    delta.map (·.addr) == [17, 16] && v.events.toList == s.events.toList ++ delta.reverse)
  -- Removing a redundant write still changes the tape.
  let missing := cs.map fun i => if i.pc == 226 then {i with ops := i.ops.take 2} else i
  let s := seed (some 129) (some 0)
  let .ok (a, u) := Codec.invoke cs .put layout 128 s 16 | throw (IO.userError "both stores")
  let .ok (b, v) := Codec.invoke missing .put layout 128 s 16 | throw (IO.userError "one store")
  require "deleted store" ((Codec.validate missing).isOk && !CodecIR.check codecImage missing cc &&
    a == b && u.bytes == v.bytes && u.events.size == v.events.size + 1)
  -- Read the second digit early. R8 carries it across packet boundaries.
  let early := cs.map fun i =>
    if i.pc == 272 then {i with ops := Codec.ops292 ++ [.unary .COPY .R8 .RDX] ++ i.ops}
    else if i.pc == 292 then {i with ops := [.unary .COPY .RDX .R8]}
    else i
  let .ok (a, u) := Codec.invoke cs .get layout 0 s 16 | throw (IO.userError "original reads")
  let .ok (b, v) := Codec.invoke early .get layout 0 s 16 | throw (IO.userError "early read")
  let delta := u.events.toList.drop s.events.size
  require "reversed reads" ((Codec.validate early).isOk && !CodecIR.check codecImage early cc &&
    a == 2 && a == b && u.bytes == v.bytes && delta.map (·.addr) == [16, 17, 32] &&
    v.events.toList == s.events.toList ++ (delta.take 2).reverse ++ delta.drop 2)
  IO.println "Rejected padding, malformed rules, shift, branch, incomplete and split RET."
  IO.println "Deleted store and reversed reads preserved counts and bytes but changed the tape."
  IO.println "PC 251 returned 2 vs 1 with identical caller. Put 128 wrote 16 then 17 with identical bytes."

def conversions (ls : List Varint.Instr) (cs : List Codec.Instr) : IO Unit := do
  let .ok lv := ghidraLengthToVex ls | throw (IO.userError "length to VEX")
  let .ok cv := ghidraCodecToVex cs | throw (IO.userError "codec to VEX")
  let .ok lg := vexToGhidraLengthPackets lv | throw (IO.userError "length round trip")
  let .ok cg := vexToGhidraCodecPackets cv | throw (IO.userError "codec round trip")
  for x in edges do
    let out := (runGhidraLength ls 32 x ()).toOption
    require "converted length" (out.isSome && (Vex.runLength lv 32 x ()).toOption == out &&
      (runGhidraLength (lengthPacketsToInstrs lg) 33 x ()).toOption == out)
  let mut s := seed (some 129) (some 0)
  for x in ([128, 0, 1, 127, 129, 255, 256, 16383] : List UInt64) do
    for e in [Codec.Entry.put, .get] do
      let arg := if e == .put then x else 0
      let .ok out := Codec.invoke cs e layout arg s 16 | throw (IO.userError "codec")
      require "converted codec" ((Vex.invokeCodec cv e layout arg s 16).toOption == some out &&
        (Codec.invoke (codecPacketsToInstrs cg) e layout arg s 17).toOption == some out)
      compareCall cs (if e == .put then .put x else .get) s
      s := out.2

public def main : IO Unit := do
  require "pinned" (Length.check lengthImage Varint.code (List.replicate Varint.code.length {}) &&
                    CodecIR.check codecImage Codec.code (List.replicate Codec.code.length {}))
  for k in [0, 17, 1000000] do
    let ls := Variants.length k
    let cs := Variants.codec k
    require "hand-written candidates" (ls != Varint.code && cs != Codec.code &&
      Length.check lengthImage ls (Variants.lengthCert k) &&
      CodecIR.check codecImage cs (Variants.codecCert k) &&
      (Codec.decode cs matches .error .profileMismatch))
    compareLength ls
    compareCall cs (.put 128) (seed (some 129) (some 0))
  conversions (Variants.length 17) (Variants.codec 17)
  IO.println "Hand-written families passed, including conversion to VEX and back at k = 17."
  controls
  -- Exercise live data and control temporaries throughout both fixtures.
  let plan := fun pc => Rule.mk (pc + 1) true
  let ls := Varint.code.map fun i => Length.edit (plan i.pc) i
  let cs := Codec.code.map fun i => CodecIR.edit (plan i.pc) i
  require "dense candidates" (Length.check lengthImage ls (Varint.code.map fun i => plan i.pc) &&
    CodecIR.check codecImage cs (Codec.code.map fun i => plan i.pc) && (Codec.validate cs).isOk)
  compareLength ls
  for x in [:16384] do
    compareCall cs (.put x.toUInt64) (seed none none)
    if x < 128 then compareCall cs .get (seed (some x.toUInt8) none)
    compareCall cs .get (seed (some (128 + x / 128).toUInt8) (some (x % 128).toUInt8))
  IO.println "Native agreement on 30 length, 16384 put, 128 one-byte get, 16384 two-byte get."
