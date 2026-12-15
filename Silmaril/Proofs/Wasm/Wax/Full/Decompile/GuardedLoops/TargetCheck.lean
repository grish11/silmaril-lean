module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

section

open Target Validate

def ltypes (r : Nat) : Array BValType := (.i32 :: .i32 :: List.replicate r .i32).toArray
open GuardedLoops.Slots (pair)

def tctx (r : Nat) (ls : List (List BValType)) : Ctx :=
  { moduleCtx (GuardedLoops.target .exit) false with locals := ltypes r, labels := ls }

private theorem getTy {i r : Nat} (h : i < 2 + r) : (ltypes r)[i]? = some .i32 := by
  have ht : ltypes r = (List.replicate (2 + r) .i32).toArray := by rw [Nat.add_comm]; rfl
  simp [ht, h]

attribute [local cbv_opaque] ltypes Array.setIfInBounds
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem tail (ls : List (List BValType)) (r a d : Nat) (e : ls[d]? = some []) (b : ls[1]? = some []) (h : a < 2 + r) (v : Array Bool) :
    checkSeq (tctx r ls) { init := v } (terminal a d) =
      .ok { unr := true, init := v.setIfInBounds a true } := by
  have ga := getTy h
  have gk := getTy (i := 1) (r := r) (by omega)
  conv at ga => lhs; cbv
  conv at gk => lhs; cbv
  conv at e => lhs; cbv
  conv at b => lhs; cbv
  repeat' (cbv; first | erw [ga] | erw [gk] | erw [e] | erw [b])
  cbv

private theorem onePair (ls : List (List BValType)) (r a b : Nat) (ha : a < 2 + r) (hb : b < 2 + r)
    (v : Array Bool) (ts : List BInstr) :
    checkSeq (tctx r ls) { init := v } (pair (R := .binary) id (a, b) ++ ts) =
      checkSeq (tctx r ls) { init := v.setIfInBounds b true } ts := by
  have ga := getTy ha
  have gb := getTy hb
  conv at ga => lhs; cbv
  conv at gb => lhs; cbv
  repeat' (cbv; first | erw [ga] | erw [gb])
  cbv

private theorem child (r a : Nat) (ha : a < 2 + r) (ls : List (List BValType))
    (v w : Array Bool) (ts us : List BInstr)
    (ih : checkSeq (tctx r ([] :: [] :: ls)) { init := v } ts = .ok { unr := true, init := w }) :
    checkSeq (tctx r ls) { init := v } (wrap a ts :: us) = checkSeq (tctx r ls) { init := v } us := by
  have ga := getTy ha
  conv at ga => lhs; cbv
  conv at ih => lhs; cbv
  cbv
  erw [ga]
  cbv
  erw [ih]
  cbv

theorem targetArm {r c p} (h : Within r c p) (ls : List (List BValType))
    (d : Nat) (e : ls[d]? = some []) (b : ls[1]? = some []) (v : Array Bool) :
    ∃ u, checkSeq (tctx r ls) { init := v } (arm c d p) = .ok { unr := true, init := u } := by
  induction p generalizing c ls d v with
  | exit => exact ⟨_, tail ls r _ d e b h.active v⟩
  | op a p ih =>
    obtain ⟨u, hu⟩ := ih h.op ls d e b (v.setIfInBounds (GuardedLoops.Slots.edge c a).2 true)
    exact ⟨u, (onePair ls r _ _ h.pair.1 h.pair.2 v _).trans hu⟩
  | child q p iq ip =>
    obtain ⟨w, hw⟩ := iq h.inner ([] :: [] :: ls) (d + 2) (by simpa using e) rfl v
    obtain ⟨u, hu⟩ := ip h.rest ls d e b v
    exact ⟨u, (child r _ h.active ls v w _ _ hw).trans hu⟩

end

section

open Target Validate

open GuardedLoops.Slots (pair start)

private theorem scan (p : Plan) (c : GuardedLoops.Slots.Cursor) (d : Nat) :
    uncovered? (arm c d p) = none ∧ exprProposals (arm c d p) = [] := by
  induction p generalizing c d with
  | exit => cbv
  | op a p ih =>
    simp only [arm, pair, List.cons_append, List.nil_append, uncovered?, exprProposals,
      preorderList, Target.Instr.preorder]
    exact ih _ _
  | child q p iq ip =>
    obtain ⟨a, b⟩ := iq c (d + 2)
    obtain ⟨j, k⟩ := ip (GuardedLoops.Slots.leave c (finish c q)) d
    unfold uncovered? at a j
    unfold exprProposals at b k
    simp only [arm, wrap, uncovered?, exprProposals, preorderList, Target.Instr.preorder,
      List.cons_append, List.nil_append, List.append_nil, List.find?_cons, List.find?_append,
      List.flatMap_cons, List.flatMap_append, a, b, j, k]
    cbv
    exact ⟨rfl, trivial⟩

private theorem pre (xs : Plan) :
    uncovered? (GuardedLoops.code xs) = none ∧ exprProposals (GuardedLoops.code xs) = [] := by
  simp only [GuardedLoops.code, wrap, uncovered?, exprProposals, preorderList, Target.Instr.preorder,
    List.cons_append, List.nil_append, List.append_nil]
  obtain ⟨h, g⟩ := scan xs start 2
  unfold uncovered? at h
  unfold exprProposals at g
  simp only [List.find?_cons, List.find?_append, List.flatMap_cons, List.flatMap_append, h, g]
  cbv
  exact ⟨rfl, trivial⟩

private theorem noprops (r : Nat) : (List.replicate r (.i32 : BValType)).flatMap (·.proposals) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, List.flatMap_cons]; exact ih

private theorem allOk (r : Nat) (c : Ctx) : (List.replicate r .i32).all c.valOk = true := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, List.all_cons, ih]; rfl

attribute [local cbv_opaque] arm uncovered? exprProposals count Array.ofFn
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem checked (xs : Plan) : checkModule (target xs) false = .ok := by
  obtain ⟨h, g⟩ := pre xs
  rw [target]
  have p := noprops (count xs)
  have a := allOk (count xs) (moduleCtx (GuardedLoops.target .exit) false)
  conv at p => lhs; cbv
  conv at a => lhs; cbv
  repeat' (cbv; first | erw [h] | erw [g] | erw [p] | erw [a])
  cbv
  have hu (v : Array Bool) := Classical.choose_spec (targetArm (whole xs) [[],[],[],[]] 2 rfl rfl v)
  conv at hu => intro v; lhs; cbv
  erw [hu]
  cbv

end

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
