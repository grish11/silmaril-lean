module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Room.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Operand

/-! # Correctness of the resident interpreter's Core instruction sequences -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

section Operands

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {args : List Cell}

/-- An accessible operand evaluates to its image value, preserving the store and frame. -/
theorem term_eval {t : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    EvalExpr P host s f t.emit s f [.i32 (t.eval im args)] :=
  Proofs.term_eval hm hp hmax hl ha safe

/-- The comparison yields the Wasm boolean (1 or 0) for the specified relation. -/
theorem compare_eval (op : Rel) {x y : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hx : x.safe im args mi.pages) (hy : y.safe im args mi.pages) :
    EvalExpr P host s f (compare op x y) s f
      [.i32 (bool32 (op.test (x.eval im args) (y.eval im args)))] :=
  Proofs.compare_eval op hm hp hmax hl ha hx hy

/-- A checked destination evaluates to its byte address in memory zero. -/
theorem dest_eval {t : Dest}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    EvalExpr P host s f t.emit s f [.i32 (BitVec.ofNat 32 (t.eval im args).address)] :=
  Proofs.dest_eval hm hp hmax hl ha safe

end Operands

end Silmaril.Wasm.Execution.ForthEngine.Step
