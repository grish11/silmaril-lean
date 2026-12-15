module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Tests

open Wasm.Validation FnBodyRoundTrip

private def i32 := Ty.num (.int .i32)
private def i64 := Ty.num (.int .i64)

private def signature (ps : List CValType) (r : CValType) : DefType :=
  .defn (.group (.cons (.sub true .nil (.func (Ty.ofList ps) (.cons r .nil))) .nil)) 0

private def ctx : Context := { funcs := [signature [] i32, signature [i32, i64, i32] i64] }

private theorem inputs : IntegerInputs ctx where
  localInt _ _ h := by simp [ctx] at h
  paramInt _ d ps rs h sig v hv := by
    have hd : d ∈ ctx.funcs := List.mem_of_getElem? h
    simp only [ctx, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · change some (Ty.nil, Ty.cons i32 .nil) = some (ps, rs) at sig
      cases sig
      cases hv
    · change some (Ty.ofList [i32, i64, i32], Ty.cons i64 .nil) = some (ps, rs) at sig
      cases sig
      change v ∈ [i32, i64, i32] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- A nullary call inside a ternary call with two integer widths. -/
public theorem mixed_source :
    let a := Operand.call ⟨Convert.idx 0⟩ (.int .i32) []
    let b := Operand.call ⟨Convert.idx 1⟩ (.int .i64) [a, .int .i64 0, .int .i32 1]
    ∃ s ss, fbWax s ss = [b.wax] ∧ ∀ x ∈ s :: ss, StmtRT x := by
  let a := Operand.call ⟨Convert.idx 0⟩ (.int .i32) []
  let b := Operand.call ⟨Convert.idx 1⟩ (.int .i64) [a, .int .i64 0, .int .i32 1]
  have ha : Value ctx a :=
    .call _ _ _ (d := signature [] i32) (ps := .nil) (rs := .cons i32 .nil)
      rfl rfl rfl rfl (by simp)
  have hb : Value ctx b :=
    .call _ _ _ (d := signature [i32, i64, i32] i64) (ps := Ty.ofList [i32, i64, i32])
      (rs := .cons i64 .nil) rfl rfl rfl rfl (by simp [ha, Value.int])
  exact source inputs (Body.last hb rfl)

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Tests
