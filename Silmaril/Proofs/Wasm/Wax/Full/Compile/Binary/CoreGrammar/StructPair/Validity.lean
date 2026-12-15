module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Validation.Modules

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

private def body (u : CTypeUse) : CCompType :=
  .struct (.cons (.field .const (.val (.refv (.ref true (.use u))))) .nil)

private def link (k : Nat) : CSubType := .sub true .nil (body (.recv k))

private def rolled : CRecType := .group (.cons (link 1) (.cons (link 0) .nil))

private def projection (k : Nat) : DefType := .defn rolled k

-- Rolling substitutes the relative indices 1 and 0. Closing over earlier
-- definitions leaves both references bound by this group.
private theorem roll (C : Context) (n : Nat) (hn : n + 1 < 2 ^ 32) (hc : C.types.length = n) :
    C.rollGroup (corePair n hn) = [projection 0, projection 1] := by
  have hr : rollrt n (liftRec (corePair n hn)) = rolled := by
    simp [corePair, coreMember, liftRec, liftSub, liftComp, liftField, liftStorage, liftVal,
      liftRef, liftHeap, liftTypeIdx, Wasm.Idx.toNat, Ty.ofList, rollrt, Ty.length, Ty.subst,
      rolled, link, body]
  rw [Context.rollGroup, rolldt, hc, hr]
  rfl

private theorem body_ok {Δ : TypeCtx} {u : CTypeUse} (h : TyOk Δ u) : TyOk Δ (body u) :=
  .struct (.cons (.field (.val (.refv (.ref (.use h))))) .nil)

private theorem projection_ok (Δ : TypeCtx) (k : Nat) (hk : k < 2) : TyOk Δ (projection k) := by
  refine .defn ?_ hk
  exact .cons (.noSuper (body_ok (.recv (st := link 0) rfl)))
    (.cons (.noSuper (body_ok (.recv (st := link 1) rfl))) .nil)

private theorem member_ok (C : Context) (x : Wasm.TypeIdx) (k i : Nat) (hk : k < 2)
    (h : C.types[x.toNat]? = some (projection k)) : SubTypeOkAt C (coreMember x) i := by
  have hc : C.closeComp (coreMember x).body = body (.dt (projection k)) := by
    simp [Context.closeComp, coreMember, liftComp, liftField, liftStorage, liftVal, liftRef,
      liftHeap, liftTypeIdx, Ty.ofList, Ty.substAll, Ty.subst, Subst.all, h, body]
  exact .noSuper (hc.symm ▸ body_ok (.dt (projection_ok _ k hk)))

private theorem pair_ok (C : Context) (n : Nat) (hn : n + 1 < 2 ^ 32) (hc : C.types.length = n) :
    RecTypeOkAt { C with types := C.types ++ C.rollGroup (corePair n hn) }
      (corePair n hn).types C.types.length := by
  rw [roll C n hn hc]
  refine .cons (member_ok _ _ 1 _ (by decide) ?_) (.cons (member_ok _ _ 0 _ (by decide) ?_) .nil)
  all_goals simp [Wasm.Idx.toNat, hc]

private theorem nums_ok (ts : List Wasm.NumType) (Δ : TypeCtx) (σ : Subst) :
    TyOk Δ ((liftResult (ts.map .num)).subst σ) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (.num t) ih

private theorem single_ok (C : Context) (s : Signature) (i : Nat) :
    RecTypeOkAt C (coreSingle s).types i :=
  .cons (.noSuper (.func (nums_ok s.params _ _) (nums_ok s.results _ _))) .nil

private theorem prepend (ss : List Signature) (C : Context) (rest : List Wasm.RecType)
    (h : ∀ D : Context, D.types.length = C.types.length + ss.length → ∃ ds, TypesOk D rest ds) :
    ∃ ds, TypesOk C (ss.map coreSingle ++ rest) ds := by
  induction ss generalizing C with
  | nil => exact h C rfl
  | cons s ss ih =>
    let D := { C with types := C.types ++ C.rollGroup (coreSingle s) }
    have hd : D.types.length = C.types.length + 1 := by
      simp [D, Context.length_rollGroup, coreSingle]
    obtain ⟨_, ht⟩ := ih D (fun X hx => h X (by simp only [List.length_cons]; omega))
    exact ⟨_, .cons (single_ok D s _) ht⟩

public theorem core_valid (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    ModuleOk (coreModule pre post hs) ⟨[], []⟩ := by
  have hn : pre.length + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (module_counts pre post hs).2.2
  have ht : ∃ ds, TypesOk {} (coreModule pre post hs).types ds := by
    apply prepend
    intro C hc
    let D := { C with types := C.types ++ C.rollGroup (corePair pre.length hn) }
    obtain ⟨_, hq⟩ := prepend post D [] (fun _ _ => ⟨[], .nil⟩)
    rw [List.append_nil] at hq
    exact ⟨_, .cons (pair_ok C pre.length hn (by simpa using hc)) hq⟩
  obtain ⟨ds, ht⟩ := ht
  exact .mk ht .nil rfl rfl .nil .nil (by simp [coreModule]) .nil .nil (by simp [coreModule])
    .nil (by simp [coreModule]) .nil .nil

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair
