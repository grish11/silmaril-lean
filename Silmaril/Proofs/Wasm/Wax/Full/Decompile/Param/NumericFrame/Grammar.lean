module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Call
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Context
import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Thms
import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! Recover the located expressions and the exact postfix Core instructions together. The original
Core indices already carry the bounds needed by the projection. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody
open Silmaril.Wasm.Validation (Ty)

def Back (F : Frame) (table : List Frame) (body : Code) (code : List Wasm.Instr) : Prop :=
  Plain body ∧ ∃ bb, ResolvesBodyC table.length F.slots.length body bb ∧ Bridge.toCoreInstrs bb = .ok code

variable {F : Frame} {table : List Frame}

private theorem pre (a b : Code) :
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b := by
  induction a <;> simp_all [Target.preorderList]

private theorem Back.join {a b x y} (l : Back F table a x) (r : Back F table b y) :
    Back F table (a ++ b) (x ++ y) := by
  obtain ⟨⟨l1, l2⟩, _, hl, cl⟩ := l
  obtain ⟨⟨r1, r2⟩, _, hr, cr⟩ := r
  refine ⟨?_, _, hl.append hr, toCore_app cl cr⟩
  unfold Lower.refFuncs at l2 r2
  simp only [Plain, pre, List.flatMap_append, Lower.refFuncs, List.filterMap_append,
    l1, l2, r1, r2, List.nil_append, and_self]

private theorem back_nil : Back F table [] [] := ⟨⟨rfl, rfl⟩, [], .ofL (.nil _), by simp [Bridge.toCoreInstrs]⟩

private theorem index_back {kind} (k : Wasm.Idx kind) :
    (⟨Convert.idx k.toNat⟩ : Wasm.Idx kind) = k := by
  cases k with
  | mk i => exact congrArg Wasm.Idx.mk (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem back_get (k : Wasm.LocalIdx) (hk : k.toNat < F.slots.length) :
    Back F table [.localGet (.id (Convert.localName k.toNat))] [.localGet k] := by
  refine ⟨⟨rfl, rfl⟩, _, .ofL (.localGet hk), ?_⟩
  rw [toCore_localGet (show k.toNat < 2 ^ 32 from k.1.isLt), index_back]

private theorem back_set (k : Wasm.LocalIdx) (hk : k.toNat < F.slots.length) :
    Back F table [.localSet (.id (Convert.localName k.toNat))] [.localSet k] := by
  refine ⟨⟨rfl, rfl⟩, _, .ofL (.localSet hk), ?_⟩
  rw [toCore_localSet (show k.toNat < 2 ^ 32 from k.1.isLt), index_back]

private theorem back_call (f : Wasm.FuncIdx) (hf : f.toNat < table.length) :
    Back F table [tcall f.toNat] [.call f] := by
  refine ⟨⟨rfl, rfl⟩, _, .call hf, ?_⟩
  simp only [toCore_call (j := f.toNat) f.1.isLt, index_back]

private theorem back_bin (u : Wasm.IntType) (o : Wasm.IntBinOp) :
    Back F table [.binOp (tnum u o)] [.intBinOp u o] :=
  ⟨⟨rfl, rfl⟩, _, .ofL (.binOp _ u o), toCore_binOp u o⟩

private theorem emptyHints {h : Hints} (e : relocHints Loc.dummy h = {}) : h = {} := by
  obtain ⟨b, f, g⟩ := h
  simp [relocHints] at e
  simp [e.1, e.2.1, e.2.2]

private def Tree (F : Frame) (table : List Frame) (a : Operand) : Prop :=
  ∀ t i, a.type = .int t → relocInstr Loc.dummy i = a.wax →
    ∃ code, Expr F table t i code ∧ Back F table code a.term.flatten

private theorem args (as : List Operand) (ts : List Wasm.IntType) (is : List (Instr Loc))
    (hp : ts.map (fun t => Ty.num (.int t)) = as.map (fun a => Ty.num a.type))
    (hi : relocInstrs Loc.dummy is = as.map Operand.wax) (h : ∀ a ∈ as, Tree F table a) :
    ∃ code, Args F table ts is code ∧ Back F table code (Fold.flattenList (as.map Operand.term)) := by
  induction as generalizing ts is with
  | nil =>
    cases is <;> cases ts <;> simp [relocInstrs] at hp hi
    exact ⟨[], .nil, back_nil⟩
  | cons a as ih =>
    cases is <;> cases ts <;> simp [relocInstrs] at hp hi
    rename_i i is t ts
    obtain ⟨x, hx, bx⟩ := h a (by simp) t i hp.1.symm hi.1
    obtain ⟨y, hy, by'⟩ := ih ts is hp.2 hi.2 (fun b hb => h b (by simp [hb]))
    exact ⟨_, .cons hx hy, bx.join by'⟩

private theorem tree {C a} (ag : CallAgreement F table C) (h : Value C a) : Tree F table a := by
  induction h <;> intro t i ht eq
  case float | fbin => cases ht
  case int u b =>
    cases ht
    have r : relocInstr Loc.dummy i = relocInstr Loc.dummy (litWax u b) := by
      rw [← relocInstr_relocInstr Loc.dummy Loc.dummy i, eq]; rfl
    obtain ⟨lo, lop, li, lc, rfl⟩ := ElabSteps.lit_of_reloc _ b i r
    obtain ⟨bc, h1, h2⟩ := ResolvesBodyC.constInt (nf := table.length) (n := F.slots.length) u b
    exact ⟨_, .lit b lo lop li lc, ⟨rfl, rfl⟩, _, h1, h2⟩
  case get k u slot =>
    obtain ⟨w, hk, rfl⟩ := (ag.lookup _ _).mp slot
    cases ht
    obtain ⟨d, l, h⟩ := i
    cases d <;> simp [Operand.get, relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at eq
    rename_i x
    rw [emptyHints eq.2]
    exact ⟨_, .get x l (congrArg Located.desc eq.1) hk, back_get k (List.getElem?_eq_some_iff.mp hk).1⟩
  case ibin u o a b _ _ types ha hb =>
    cases ht
    obtain ⟨d, l, h⟩ := i
    cases op : Convert.intBinOp o with
    | some z =>
      cases d <;> simp [Operand.ibin, binBody, op, relocInstr, relocDesc, Convert.mk,
        Instr.noLoc, Instr.ofDesc] at eq
      rename_i z' ia ib
      rw [emptyHints eq.2]
      obtain ⟨_, ea, ba⟩ := ha _ _ types.1 eq.1.2.1
      obtain ⟨_, eb, bb⟩ := hb _ _ types.2 eq.1.2.2
      have hz : z'.desc = z := congrArg Located.desc eq.1.1
      refine ⟨_, .bin z' l (hz ▸ op) ea eb, ?_⟩
      simpa [Operand.ibin, Fold.Term.flatten, Fold.flattenList, Fold.withBodies] using
        (ba.join bb).join (back_bin u o)
    | none =>
      cases d <;> simp [Operand.ibin, binBody, op, relocInstr, relocDesc, Convert.method,
        Convert.mk, Instr.noLoc, Instr.ofDesc] at eq
      rename_i callee is
      obtain ⟨⟨hc, hi⟩, hh⟩ := eq
      obtain ⟨cd, r, g⟩ := callee
      cases cd <;> simp [relocInstr, relocDesc] at hc
      rename_i ia m
      rcases is with _ | ⟨ib, _ | _⟩ <;> simp [relocInstrs] at hi
      rw [emptyHints hh, emptyHints hc.2]
      obtain ⟨_, ea, ba⟩ := ha _ _ types.1 hc.1.1
      obtain ⟨_, eb, bb⟩ := hb _ _ types.2 hi
      have hm : m.desc = rotName o := by
        simpa [rotName, relocIdent, Convert.ident, Convert.L, Located.noLoc] using congrArg Located.desc hc.1.2
      refine ⟨_, .rot m l r op hm ea eb, ?_⟩
      simpa [Operand.ibin, Fold.Term.flatten, Fold.flattenList, Fold.withBodies] using
        (ba.join bb).join (back_bin u o)
  case call f u as d ps rs hf sig hp hr _ ih =>
    obtain ⟨G, hg, pars, res⟩ := ag.target hf sig
    have e : u = .int G.result := by simpa [res] using hr.symm
    subst u
    cases ht
    obtain ⟨d, l, h⟩ := i
    cases d <;> simp [Operand.call, relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at eq
    rename_i callee is
    obtain ⟨⟨hc, hi⟩, hh⟩ := eq
    obtain ⟨cd, r, g⟩ := callee
    cases cd <;> simp [relocInstr, relocDesc] at hc
    rename_i x
    rw [emptyHints hh, emptyHints hc.2]
    obtain ⟨_, ex, bx⟩ := args as _ is (pars.symm.trans hp) hi ih
    exact ⟨_, .call x l r (congrArg Located.desc hc.1) hg ex,
      bx.join (back_call f (List.getElem?_eq_some_iff.mp hg).1)⟩

inductive Stmts (F : Frame) (table : List Frame) : List (Instr Loc) → Code → Prop
  | last {i a} (h : Expr F table F.result i a) : Stmts F table [i] a
  | put {t k i a is b} x l (hx : x.desc = Convert.localName k)
      (hk : F.slots[k]? = some t) (h : Expr F table t i a) (hs : Stmts F table is b) :
      Stmts F table (.mk (.set x none i) l {} :: is) (a ++ [.localSet (.id (Convert.localName k))] ++ b)

private theorem stmts {C xs ws} (ag : CallAgreement F table C) (h : Body C (.int F.result) xs ws)
    (is : List (Instr Loc)) (e : relocInstrs Loc.dummy is = ws) :
    ∃ body, Stmts F table is body ∧ Back F table body (Fold.flattenList xs) := by
  induction h generalizing is with
  | last h ht =>
    rcases is with _ | ⟨i, _ | _⟩ <;> simp [relocInstrs] at e
    obtain ⟨a, ha, ba⟩ := tree ag h _ i ht e
    exact ⟨a, .last ha, by simpa [Fold.flattenList] using ba⟩
  | put k hv hs _ ih =>
    obtain ⟨t, hk, ht⟩ := (ag.lookup _ _).mp hs
    rcases is with _ | ⟨⟨d, l, g⟩, is⟩ <;> simp [relocInstrs] at e
    obtain ⟨b, hb, bb⟩ := ih is e.2
    have eq := e.1
    cases d <;> simp [relocInstr, relocDesc, setWax, Convert.mk, Instr.noLoc, Instr.ofDesc] at eq
    rename_i x op v
    cases op <;> simp at eq
    rw [emptyHints eq.2]
    obtain ⟨a, ha, ba⟩ := tree ag hv _ v ht eq.1.2
    refine ⟨_, .put x l (congrArg Located.desc eq.1.1) hk ha hb, ?_⟩
    simpa [Fold.Term.flatten, Fold.flattenList, Fold.withBodies] using
      (ba.join (back_set k (List.getElem?_eq_some_iff.mp hk).1)).join bb

inductive Decls : Nat → List Wasm.IntType → List (Instr Loc) → Prop
  | nil k : Decls k [] []
  | cons {k t i ts is} (hd : DeclShaped t k i) (hs : Decls (k + 1) ts is) : Decls k (t :: ts) (i :: is)

private theorem decls_cons (k) (t : Wasm.IntType) (ts : List Wasm.IntType) :
    declsOf k ((t :: ts).map Wasm.NumType.int) =
      (DStmt.decl k).wax t :: declsOf (k + 1) (ts.map Wasm.NumType.int) := by
  simp only [declsOf, List.map_cons, List.zipIdx_cons, Nat.add_zero, List.cons.injEq]
  refine ⟨rfl, List.ext_getElem (by simp) ?_⟩
  intros; simp [Nat.add_assoc]

theorem grammarAt {C xs ws} (ag : CallAgreement F table C) (h : Body C (.int F.result) xs ws)
    (ts : List Wasm.IntType) (k : Nat) (is : List (Instr Loc))
    (eq : relocInstrs Loc.dummy is = declsOf k (ts.map Wasm.NumType.int) ++ ws) :
    ∃ ds js body, is = ds ++ js ∧ Decls k ts ds ∧ Stmts F table js body ∧ Back F table body (Fold.flattenList xs) := by
  induction ts generalizing k is with
  | nil =>
    obtain ⟨_, hs, hb⟩ := stmts ag h is eq
    exact ⟨[], is, _, rfl, .nil _, hs, hb⟩
  | cons t ts ih =>
    rw [decls_cons] at eq
    cases is with
    | nil => cases eq
    | cons i is =>
      obtain ⟨e, es⟩ := List.cons.inj eq
      have hd := declShaped_of_reloc Loc.dummy t k i (by
        rw [← relocInstr_relocInstr Loc.dummy Loc.dummy i, e])
      obtain ⟨ds, js, body, rfl, ht, hs, hb⟩ := ih (k + 1) is es
      exact ⟨i :: ds, js, body, rfl, .cons hd ht, hs, hb⟩

theorem grammar {xs ws} (h : Body F.entry (.int F.result) xs ws)
    (ts : List Wasm.IntType) (k : Nat) (is : List (Instr Loc))
    (eq : relocInstrs Loc.dummy is = declsOf k (ts.map Wasm.NumType.int) ++ ws) :
    ∃ ds js body, is = ds ++ js ∧ Decls k ts ds ∧ Stmts F [F] js body ∧ Back F [F] body (Fold.flattenList xs) :=
  grammarAt (agrees F).calls h ts k is eq

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
