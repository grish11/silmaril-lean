module

import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Thms
public meta import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Tests

private meta def agrees (p : Tree) (text : String) (w : Root := .wrapped) : Bool := Id.run do
  let .ok m := parseString text | return false
  let .ok printed := Render.render m | return false
  if printed != render p w then return false
  let .ok m' := parseBytes printed.toUTF8 | return false
  let .ok c := RoundTrip.compileCore m' | return false
  if !Bridge.moduleEq c (core p w) then return false
  let .ok o := Pipeline.toOutput {} m | return false
  let .ok bytes := Pipeline.compile {} text.toUTF8 | return false
  let .ok bare := Binary.moduleBytes o.payload | return false
  let .ok d := Binary.Decode.decodeModule bytes | return false
  return bytes == withNames p o w && bare == stripped p w &&
    d.output.metadata.names.labels == o.metadata.names.labels &&
    [bytes, bare].all fun b => (Wasm.Binary.Core.decode? b).any fun c =>
      Bridge.moduleEq c (core p w) && (Wasm.Validation.validate? c).isSome && recoverRoot c == some (w, p) && readRoot w c == some p

private meta def mixed (i : Nat) : Tree :=
  .op .bind (.nest (.op .bind (.nest (.op .bind (.exit i)) (.op .k (.exit 1))))
    (.op .n (.op .bind (.nest (.exit 0) (.exit 0)))))

-- Three choices at the same site. After the children, the next binding uses slot 5.
#guard [0, 1, 2].all fun i => agrees (mixed i) (render (mixed i))
#guard slots Slots.start (mixed 2).layout == [2, 3, 4, 5]

-- A keyword used by the generated-name allocator, then a repeated source name.
private meta def shadow := "fn f(n:i32,k:i32){'loop: do {while n:(n-=k){" ++
  "'loop: do {while n:(n-=k){br_if 'loop k;}}br_if 'loop k;}}k=n;}"

#guard agrees (.nest (.exit 0) (.exit 0)) shadow
#guard !agrees (.nest (.exit 1) (.exit 0)) shadow
#guard (Pipeline.compile {} shadow.toUTF8).toOption !=
  (Pipeline.compile {} (render (.nest (.exit 0) (.exit 0))).toUTF8).toOption

-- Reject generated or absent labels, wrong back edges, and reuse of a child's slot.
#guard [0, 1, 3, 4, 6, 7, 8].all fun i => (recognize Slots.start 2 (terminal 0 i)).isNone
#guard (recognize Slots.start 2 ((terminal 0 5).take 6 ++ [.br 4])).isNone
#guard (recognize Slots.start 1 (enclose 0 (numeric Slots.start (.op .bind (.exit 1))) ::
  .localGet 0 :: .localSet 2 :: terminal 2 2)).isNone

-- The deepest source exit crosses the one-byte unsigned LEB boundary.
private meta def deep := (List.range 42).foldl (fun p _ => Tree.nest p (.exit 0)) (.exit 42)
#guard agrees deep (render deep)

-- The same two source positions have depths 4 and 9 across three different frames.
private meta def alternating (i : Nat) : Tree :=
  .op .bind (.bare (.nest (.bare (.op .bind (.exit i)) (.exit 1)) (.op .n (.exit 0)))
    (.op .bind (.nest (.exit 1) (.exit 0))))

#guard [0, 1].all fun i => agrees (alternating i) (render (alternating i))
#guard slots Slots.start (alternating 1).layout == [2, 3, 4]
#guard (List.range 12).filter (fun d =>
  (recognizeAt (.bare (.wrapped (.bare .base))) Slots.start 2 (terminal 0 d)).isSome) == [4, 9]

-- A bare loop between two source blocks of the same name. The inner block shadows
-- the outer one until its closing brace. The bare continuation again sees the outer one.
private meta def repeated := "fn f(n:i32,k:i32){'loop:do{while n:(n-=k){while n:(n-=k){" ++
  "'loop:do{while n:(n-=k){br_if 'loop k;}}br_if 'loop k;}br_if 'loop k;}}k=n;}"

#guard agrees (.bare (.nest (.exit 0) (.exit 0)) (.exit 0)) repeated
#guard !agrees (.bare (.nest (.exit 1) (.exit 0)) (.exit 0)) repeated

-- No admitted name exists before the first block or after its closing brace.
#guard agrees .step (render .step .bare) .bare
#guard agrees (.bare .step .step) (render (.bare .step .step) .bare) .bare
#guard (recoverRoot (core (.exit 0) .bare)).isNone
#guard (recoverRoot (core (.nest (.exit 0) (.exit 0)) .bare)).isNone
#guard (recoverRoot (core (.nest (.bare (.exit 1) (.exit 0)) .step) .bare)).isNone
#guard agrees (.nest .step .step) (render (.nest .step .step) .bare) .bare
#guard (recognize Slots.start 0 ((updateOnly 0).take 4 ++ [.br 2])).isNone
#guard (Pipeline.compile {} "fn f(n:i32,k:i32){while n:(n-=k){br_if 'loop k;}k=n;}".toUTF8).toOption.isNone

-- Two genuine targets inside the bare subtree. Leaving it restores slot 2 and retains slot 3.
private meta def uncovered (i : Nat) : Tree :=
  .op .bind (.bare (.nest (.nest (.bare (.op .bind (.exit i)) (.exit 1)) (.exit 0)) .step)
    (.op .bind .step))

#guard [0, 1].all fun i => agrees (uncovered i) (render (uncovered i) .bare) .bare
#guard slots Slots.start (uncovered 1).layout == [2, 3, 4]
#guard (recoverRoot (core (uncovered 2) .bare)).isNone
#guard (recover (core (uncovered 1) .bare)).isNone
#guard (readRoot .bare (core (mixed 1))).isNone

-- The same visible block permits a branch or just the shared step.
#guard [Tree.step, .exit 0].all fun p => agrees p (render p)
#guard (recognize Slots.start 1 (updateOnly 1)).isNone
#guard (recognize Slots.start 1 ((updateOnly 0).take 4 ++ [.br 2])).isNone
#guard (recognize Slots.start 1 (terminal 0 5)).isNone

-- The two wrapped loops omit their own exits. The innermost bare child can still
-- exit through the intervening wrapper to the outermost source block.
private meta def optional (last : Tree) : Tree :=
  .op .bind (.nest (.bare (.op .bind last) .step) (.op .bind .step))

#guard [Tree.step, .exit 0, .exit 1].all fun t => agrees (optional t) (render (optional t))
#guard slots Slots.start (optional .step).layout == [2, 3, 4]
#guard (recoverRoot (core (optional (.exit 2)))).isNone

-- An exit before a copy and an exit after it have different Core modules.
private meta def early : Tree := .before 0 (.op .k .step)
private meta def probe := "fn f(n:i32,k:i32){'X:do{while n:(n-=k){br_if 'X k;k=n;}}k=n;}"

#guard agrees early probe && agrees early (render early)
#guard (Render.stmts 0 [branchTo "X" ⟨.dummy, .dummy, .dummy⟩,
  Source.assignment (.k, ⟨.dummy, .dummy, .dummy⟩)]).toOption.any fun body =>
    agrees early ("fn f(n:i32,k:i32){'X:do{while n:(n-=k){" ++ body ++ "}}k=n;}")
#guard !agrees (.op .k (.exit 0)) probe
#guard recognize Slots.start 1 (.localGet 1 :: .brIf 2 :: .localGet 0 :: .localSet 1 ::
  updateOnly 0) == some early
#guard recognize Slots.start 1 (numeric Slots.start (.before 0 .step)) == some (.exit 0)
#guard (recoverRoot (core early .bare)).isNone
#guard [0, 1, 3, 5].all fun d =>
  (recognize Slots.start 1 (.localGet 1 :: .brIf d :: numeric Slots.start (.op .k .step))).isNone
#guard (recognize Slots.start 1 (.localGet 0 :: .brIf 2 :: numeric Slots.start (.op .k .step))).isNone
#guard (recognize Slots.start 1 [.localGet 1, .brIf 2, .localGet 0, .localSet 1]).isNone

-- The fallthrough can allocate, enter a child, and exit again after the child restores n.
private meta def fallthrough : Tree :=
  .op .bind (.before 0 (.nest (.bare (.before 1 (.before 0 (.op .bind (.exit 1)))) .step)
    (.before 0 (.op .k (.op .bind .step)))))

#guard agrees fallthrough (render fallthrough)
#guard slots Slots.start fallthrough.layout == [2, 3, 4]
#guard agrees (.nest early .step) (render (.nest early .step) .bare) .bare

-- No source target, wrong condition, wrong step, missing post-copy, or extra field.
-- Parse successfully before comparing errors so a parser rejection cannot pass the test.
private meta def stillRejected (src : String) : Bool := Id.run do
  let .ok m := parseString src | return false
  let .error err := fieldRender m | return false
  let .error after := Render.render m | return false
  return err == after && (Render.Guarded.module? m).isNone

#guard stillRejected "fn f(n:i32,k:i32){while n:(n-=k){br_if 'loop k;}k=n;}"
#guard stillRejected "fn f(n:i32,k:i32){'X:do{while n:(n-=k){br_if 'X n;}}k=n;}"
#guard stillRejected "fn f(n:i32,k:i32){while n:(n+=k){}k=n;}"
#guard stillRejected "fn f(n:i32,k:i32){while n:(n-=k){}}"
#guard stillRejected (probe ++ " fn g(){}")

-- The ordinary printer still handles a non-loop function without canonicalization.
#guard (parseString "fn f(n:i32,k:i32){k=n;}").toOption.any fun m =>
  (fieldRender m).toOption.any fun text => (Render.render m).toOption == some text

-- Conversion starts from Core and produces an explicit loop and if. Preserve that
-- successful route even when the Core also has a stepped-while representative.
private meta def convertsUnchanged (p : Tree) (w : Root) : Bool := Id.run do
  let c := core p w
  let .ok ast := Convert.decompile c | return false
  let .ok text := fieldRender ast | return false
  let .ok result := RoundTrip.pipeline c | return false
  return (Render.Guarded.module? ast).isNone && (Render.render ast).toOption == some text &&
    Bridge.moduleEq result c

#guard convertsUnchanged early .wrapped
#guard convertsUnchanged (.nest (.op .bind (.exit 0)) .step) .bare

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Tests
