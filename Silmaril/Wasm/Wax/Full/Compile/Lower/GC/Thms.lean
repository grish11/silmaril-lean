module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs

@[expose] public section

/-! # Laws of the gc lowering

* **The immediates are lossless.** A cast, test or `ref.null` carries its reference
  type as an immediate (`refType remap`). When the type-name remap is injective, as
  upstream's `make_type_remap` is on declared names, distinct Wax reference types get
  distinct immediates. So the lowering keeps every type, nullability bit and exactness
  flag, and a decompiler can recover them.
* **Casts on the supported profile.** Every cast between references lowers to
  something (`castTo_ref_isSome`). A cast inside the `any` hierarchy is exactly one
  `ref.cast` to the lowered target (`castTo_any_any`). Boxing is `ref.i31`, after a
  wrap from `i64`.
* **Reference equality** is `ref.eq`, and `!=` is its negation. A numeric operand is
  left to the numeric lane.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.GC

open Target

theorem index_injective {remap : String → String} (h : Function.Injective remap) {x y : Ident}
    (e : index remap x = index remap y) : x.desc = y.desc := h (by simpa [index] using e)

theorem heapType_injective {remap : String → String} (h : Function.Injective remap)
    {a b : HeapType} (e : heapType remap a = heapType remap b) : Full.Lower.GC.sameHeap a b := by
  cases a <;> cases b <;> simp_all [heapType, sameHeap, index, h.eq_iff]

theorem refType_injective {remap : String → String} (h : Function.Injective remap)
    {a b : RefType} (e : refType remap a = refType remap b) :
    a.nullable = b.nullable ∧ sameHeap a.typ b.typ := by
  simp only [refType, Target.RefType.mk.injEq] at e
  exact ⟨e.1, heapType_injective h e.2⟩

theorem castTo_ref_isSome (remap : String → String) (s r : RefType) :
    (castTo remap (.ref s) r).isSome := by
  rcases r with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    simp [castTo] <;> split <;> simp

theorem castTo_any_any (remap : String → String) (s r : RefType) (hs : anyHeap s.typ)
    (hr : anyHeap r.typ) : castTo remap (.ref s) r = some [.refCast (refType remap r)] := by
  rcases s with ⟨_, hs'⟩
  rcases r with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    cases hs' <;> simp_all [castTo, anyHeap, externHeap]

theorem castTo_box (remap : String → String) (n : Bool) :
    castTo remap .i32 ⟨n, .i31⟩ = some [.refI31] ∧
      castTo remap .i64 ⟨n, .i31⟩ = some [.i32WrapI64, .refI31] := by
  simp [castTo]

theorem refEq?_eq (t : RefType) (ca cb : List TInstr) :
    refEq? .eq (.ref t) ca cb = some (ca ++ cb ++ [.refEq]) ∧
      refEq? .ne (.ref t) ca cb = some (ca ++ cb ++ [.refEq, .unOp (.i32 .eqz)]) := by
  simp [refEq?]

theorem refEq?_numeric (op : BinOp) (ca cb : List TInstr) :
    refEq? op .i32 ca cb = none ∧ refEq? op .i64 ca cb = none ∧
      refEq? op .f32 ca cb = none ∧ refEq? op .f64 ca cb = none := by
  simp [refEq?]

end Silmaril.Wasm.Wax.Full.Lower.GC
