module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Module
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Store
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms

@[expose] public section

/-! Compose production lowering of typed operands without changing the local namespace. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

abbrev Code := List Target.TInstr

def Ready (F : Frame) (T : Typing) (s : Lower.LState) : Prop :=
  (∀ k : Fin F.slots.length, s.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) ∧
  (∀ x, T.info.remap x = x)

def Emit (F : Frame) (T : Typing) (i : TypedInstr) (code : Code) : Prop :=
  ∀ L s, Ready F T s → ((Lower.lowerWith (Lower.lanesWith L) i).run T).run s = .ok (code, s)

def Emits (F : Frame) (T : Typing) (is : List TypedInstr) (code : Code) : Prop :=
  ∀ L s, Ready F T s → ∃ cs, ((is.mapM (Lower.lowerWith (Lower.lanesWith L))).run T).run s =
    .ok (cs, s) ∧ cs.flatten = code

variable {F : Frame} {T : Typing} {t : Wasm.IntType}

theorem emits_nil : Emits F T [] [] := fun _ _ _ => ⟨[], rfl, rfl⟩

theorem emits_cons {i is a b} (h : Emit F T i a) (hs : Emits F T is b) :
    Emits F T (i :: is) (a ++ b) := by
  intro L s hr
  have e := h L s hr
  obtain ⟨cs, he, rfl⟩ := hs L s hr
  refine ⟨a :: cs, ?_, rfl⟩
  simp only [ReaderT.run, StateT.run] at e he
  simp only [List.mapM_cons, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, e, he]; rfl

theorem cellType {i : TypedInstr} {c} (hi : i.info.cells = #[c])
    (hc : T.store.get c = .valtype (kVal t)) : T.valType? i = some (ival t) := by
  simp only [Typing.valType?, Typing.types, hi]
  cases t <;> simp [Typing.unpack, hc, ival, InferredType.default?, kVal, Convert.numType]

private theorem leaf {i} {e : LCTree t F.slots.length} (h : LCTree.LowTyped T t e i) :
    Emit F T i e.tcode := by
  intro L s hr
  rw [← Lower.Total.lowerAt_lanesWith L (e.depth + 2)]
  exact LCTree.lowerAt_lowTyped L T s hr.1 hr.2 h _ (le_refl _)

theorem emit_get (k : Fin F.slots.length) (x : Ident) (a) (hx : x.desc = Convert.localName k.val) :
    Emit F T (.mk (.get x) a {}) [.localGet (.id (Convert.localName k.val))] :=
  leaf (t := .i32) (.local k x a {} hx rfl)

theorem emit_lit (b : BitVec t.width) (lo lop li lc : Loc) (k)
    (hc : T.store.get k = .valtype (kVal t)) :
    Emit F T (litTypedOf (kLitAt t b lo lop li lc) k) [.const (tconst t b)] := by
  apply leaf (e := .lit b)
  cases t with
  | i32 =>
    erw [litTyped_i32]
    refine .lit32 b _ _ _ {} {} rfl rfl ?_
    unfold typedIntLeaf
    split <;> exact cellType rfl hc
  | i64 =>
    erw [litTyped_i64]
    refine .lit64 b _ _ _ _ {} {} {} rfl rfl rfl ?_
    unfold typedI64Leaf
    split <;> exact cellType rfl hc

open Lower in
theorem emit_bin {ta tb ca cb o} (op : Located BinOp) (an : Annot)
    (hop : Convert.intBinOp o = some op.desc) (hT : T.valType? ta = some (ival t))
    (ha : Emit F T ta ca) (hb : Emit F T tb cb) :
    Emit F T (.mk (.binOp op ta tb) an {}) (ca ++ cb ++ [.binOp (tnum t o)]) := by
  intro L st hr
  have ea := ha L st hr
  have eb := hb L st hr
  rw [← Total.lowerAt_lanesWith L 1] at ea eb
  rw [← Total.lowerAt_lanesWith L 2, lowerAt]
  simp only [ReaderT.run, StateT.run] at ea eb
  simp only [lowerDescWith, Instr.desc, Instr.hints, attachHintsLast]
  have hbo := binop_intBinOp o op.desc hop t
  cases t <;> simp only [ival] at hbo <;> simp [ReaderT.run, StateT.run, readThe, read, MonadReader.read, MonadReaderOf.read,
    ReaderT.read, liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
    ReaderT.bind, StateT.bind, operandType, ea, eb, hT, ival, hbo, Hints.isEmpty]

theorem emit_rot {ta tb ca cb o} (m : Ident) (am an : Annot)
    (hop : Convert.intBinOp o = none) (hm : m.desc = rotName o)
    (hT : T.valType? ta = some (ival t)) (ha : Emit F T ta ca) (hb : Emit F T tb cb) :
    Emit F T (.mk (.call (.mk (.structGet ta m) am {}) [tb]) an {})
      (ca ++ cb ++ [.binOp (tnum t o)]) := by
  intro L st hr
  rw [← Lower.Total.lowerAt_lanesWith L 2]
  exact lowerAt_rot L 1 o hop ta tb m am an {} {} hm t rfl T st hT ca cb
    (by rw [Lower.Total.lowerAt_lanesWith]; exact ha L st hr)
    (by rw [Lower.Total.lowerAt_lanesWith]; exact hb L st hr)

theorem emit_call {j is code} (x : Ident) (l : Loc) (a : Annot)
    (hx : x.desc = Convert.funcName j) (h : Emits F T is code) :
    Emit F T (.mk (.call (.mk (.get x) (annot #[] l) {}) is) a {}) (code ++ [tcall j]) := by
  intro L st hr
  obtain ⟨cs, he, rfl⟩ := h L st hr
  obtain ⟨x, lx⟩ := x
  change x = Convert.funcName j at hx
  subst x
  rw [← Lower.Total.lowerAt_lanesWith L 2, lowerAt_directCall_tcall L 1 j _ (annot #[] l) {} is a rfl T hr.2 st,
    funext (Lower.Total.lowerAt_lanesWith L 1), he]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
