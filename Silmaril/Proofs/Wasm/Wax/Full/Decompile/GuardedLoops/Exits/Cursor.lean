module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Atoms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open GuardedLoops.Source (Site update)
open Parse Fragment.ParseGrammar.Proofs.GL Param.StmtListParse Param.StmtBlockParse

theorem exitCursor {v x} (labelOK : identOrKeyword? v = some x) {ts : Array LToken} {i k : Nat} {r : List Token}
    (h : (KL ts).drop i = .brIf :: .quote :: v :: .ident "k" :: .semi :: r) :
    ∃ l, frun (statement ts (k + 6)) i = .ok (branchTo x l, i + 4) := by
  obtain ⟨z, hz⟩ := frun_startPos ts i
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨ll, hx⟩ := Param.LabelBlockParse.label_of (fdrop_succ h) labelOK
  have h3 := fdrop_succ (fdrop_succ (fdrop_succ h))
  obtain ⟨y, hy⟩ := Source.getCursor (k := k) (p := 1) h3 (.inl rfl)
  obtain ⟨l, hl⟩ := frun_spanFrom ts z (i + 4)
  have ho : frun (operand ts (k + 3)) i = .ok ((branchTo x ⟨ll, y, l⟩, .plain), i + 4) := by
    rw [operand]
    simp only [frun_bind, hz, hp, ht, ha, hx, hy, hl, frun_pure, branchTo]
  refine ⟨⟨ll, y, l⟩, ?_⟩
  have he : frun (expr ts (k + 4) 0 false) i = .ok ((branchTo x ⟨ll, y, l⟩, .plain), i + 4) := by
    rw [expr]
    simp only [frun_bind, hz, ho, Source.stop (fdrop_succ h3) (.inl rfl)]
  rw [statement]
  simp only [frun_bind, hz, hp, ht, frun_peek2 h, plainStatement, he, frun_pure]

def Parses (ns : List String) (p : Tree) (body : List Token) (n : Nat) : Prop :=
  ∀ {ts : Array LToken} {i : Nat} {r : List Token}, (KL ts).drop i = body ++ .rbrace :: r →
    ∃ bs flags, Arm ns p bs ∧ BlkSeq ts n i bs flags (i + body.length) ∧
      (KL ts).drop (i + body.length) = .rbrace :: r

/-- Attach the fixed guard and step to any successful statement-list cursor. -/
theorem whileCursor {ts : Array LToken} {i k q : Nat} {bs : List (Instr Loc)} {body r : List Token}
    (h : (KL ts).drop i = header ++ body)
    (hb : frun (stmtList ts (k + 7)) (i + 9) = .ok (bs, q))
    (hr : (KL ts).drop q = .rbrace :: r) :
    ∃ l, frun (blockInstr ts (k + 9)) i = .ok (loop bs l, q + 1) := by
  change (KL ts).drop i = .while_ :: .ident "n" :: .colon :: .lparen :: .ident "n" ::
    .minusequal :: .ident "k" :: .rparen :: .lbrace :: _ at h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have h4 := fdrop_succ h3
  have h7 := fdrop_succ (fdrop_succ (fdrop_succ h4))
  have h8 := fdrop_succ h7
  obtain ⟨bl, blk⟩ := Param.BlockParse.bracedBlock_of h8 hb hr
  obtain ⟨z, hz⟩ := frun_startPos ts i
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨g, hg⟩ := Source.getCursor (k := k + 6) (p := 0) h1 (.inr (.inr rfl))
  obtain ⟨_, hl⟩ := frun_expect (w := "'('") h3
  obtain ⟨v, hv⟩ := Source.getCursor (k := k + 4) (p := 0) (fdrop_succ (fdrop_succ h4)) (.inr (.inl rfl))
  obtain ⟨u, o, w, hu⟩ := statement_compound (op := .sub) h4 rfl hv
  let a : Site := ⟨u, v, w⟩
  have hs' : frun (hintedStatement ts (k + 8)) (i + 4) = .ok (update a o, i + 7) := by
    simp only [hintedStatement, frun_bind, frun_peek h4,
      show (Token.ident "n" == .sharp) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact hu
  obtain ⟨_, hh⟩ := frun_expect (w := "')'") h7
  obtain ⟨l, hsp⟩ := frun_spanFrom ts z (q + 1)
  refine ⟨⟨g, a, o, bl, l⟩, ?_⟩
  rw [blockInstr]
  simp only [frun_bind, hz, frun_peek h, show (Token.while_ == .quote) = false by decide,
    Bool.false_eq_true, ↓reduceIte, frun_pure, hp, ht, ha, hg, frun_accept_yes h2, hl,
    hs', hh, blk, hsp, loop]

theorem bareCursor {ts : Array LToken} {i k : Nat} {ns p body r}
    (run : Parses ns p body (k + 6))
    (h : (KL ts).drop i = header ++ (body ++ .rbrace :: r)) :
    let j := i + 9 + body.length + 1
    ∃ bs l, Arm ns p bs ∧ (KL ts).drop j = r ∧
      frun (blockInstr ts (k + 9)) i = .ok (loop bs l, j) := by
  have atBody := congrArg (List.drop 9) h
  rw [List.drop_drop] at atBody
  change (KL ts).drop (i + 9) = body ++ .rbrace :: r at atBody
  obtain ⟨bs, _, a, hs, endBody⟩ := run atBody
  obtain ⟨l, hw⟩ := whileCursor (k := k) h (stmtList_blk hs endBody) endBody
  exact ⟨bs, l, a, fdrop_succ endBody, hw⟩

theorem scopeCursor {ts : Array LToken} {i k : Nat} {ns p body v x r}
    (labelOK : identOrKeyword? v = some x) (run : Parses (x :: ns) p body (k + 6))
    (h : (KL ts).drop i = opening v ++ (body ++ .rbrace :: .rbrace :: r)) :
    let j := i + 14 + body.length + 2
    ∃ bs z l, Arm (x :: ns) p bs ∧ (KL ts).drop j = r ∧
      frun (blockInstr ts (k + 12)) i = .ok (namedBlock x z l bs, j) := by
  have wh := fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h))))
  obtain ⟨bs, l, a, hr, hw⟩ := bareCursor run wh
  let j := i + 14 + body.length + 1
  have inner := stmtList_blk (.block wh rfl (by omega) hw hr rfl (by simp) (.nil j)) hr
  obtain ⟨u, w, z, hb⟩ := Param.LabelBlockParse.blockInstr_label_do h labelOK inner hr
  exact ⟨bs, ⟨u, w, z⟩, l, a, fdrop_succ hr, hb⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
