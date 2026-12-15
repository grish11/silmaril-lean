module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Atoms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open GuardedLoops.Source (Site update)
open Parse Fragment.ParseGrammar.Proofs.GL Param.StmtListParse Param.StmtBlockParse

def Parses (p : Plan) (n : Nat) : Prop :=
  ∀ {ts : Array LToken} {i : Nat} {r : List Token}, (KL ts).drop i = items p ++ r →
    ∃ bs flags, Body p bs ∧ BlkSeq ts n i bs flags (i + (items p).length) ∧
      (KL ts).drop (i + (items p).length) = r

theorem whileCursor {ts : Array LToken} {i k : Nat} (p : Plan) {r : List Token}
    (run : Parses p (k + 6)) (h : (KL ts).drop i = header ++ (items p ++ .rbrace :: r)) :
    let j := i + 9 + (items p).length + 1
    ∃ bs l, Body p bs ∧ (KL ts).drop j = r ∧
      frun (blockInstr ts (k + 9)) i = .ok (loop bs l, j) := by
  change (KL ts).drop i = .while_ :: .ident "n" :: .colon :: .lparen :: .ident "n" ::
    .minusequal :: .ident "k" :: .rparen :: .lbrace :: _ at h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have h4 := fdrop_succ h3
  have h7 := fdrop_succ (fdrop_succ (fdrop_succ h4))
  have h8 := fdrop_succ h7
  obtain ⟨bs, _, hy, hs, hr⟩ := run (fdrop_succ h8)
  have hb := stmtList_blk hs hr
  let q := i + 9 + (items p).length
  obtain ⟨bg, hbg⟩ := frun_startPos ts (i + 8)
  obtain ⟨_, hlb⟩ := frun_expect (w := "a block") h8
  obtain ⟨_, hrb⟩ := frun_expect (w := "'}'") hr
  obtain ⟨bl, hbl⟩ := frun_spanFrom ts bg (q + 1)
  have blk : frun (bracedBlock ts (k + 8)) (i + 8) =
      .ok (⟨bs, bl⟩, q + 1) := by
    unfold q at hbl ⊢
    simp only [bracedBlock, frun_bind, hbg, hlb, hb, hrb, hbl, frun_pure]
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
  refine ⟨bs, ⟨g, a, o, bl, l⟩, hy, fdrop_succ hr, ?_⟩
  rw [blockInstr]
  simp only [frun_bind, hz, frun_peek h, show (Token.while_ == .quote) = false by decide,
    Bool.false_eq_true, ↓reduceIte, frun_pure, hp, ht, ha, hg, frun_accept_yes h2, hl,
    hs', hh, blk, hsp, loop, q]

private theorem first (p : Plan) (r : List Token) :
    ∃ t tail, items p ++ r = t :: tail ∧ continuesOnly t = false ∧ t ≠ .semi := by
  cases p with
  | op a p => cases a <;> exact ⟨_, _, rfl, rfl, by simp⟩
  | exit | child => exact ⟨_, _, rfl, rfl, by simp⟩

theorem sequence (p : Plan) (k : Nat) (lim : 3 * depth p ≤ k) : Parses p (k + 6) := by
  induction p generalizing k with
  | exit =>
    intro ts i r h
    change (KL ts).drop i = .brIf :: .quote :: .ident "e" :: .ident "k" :: .semi :: r at h
    obtain ⟨z, hz⟩ := Source.exitCursor (k := k) h
    have sep := fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h)))
    exact ⟨_, _, .exit z, .stmt h ⟨by simp, by simp, rfl, rfl⟩ (by omega) hz sep (.nil _), fdrop_succ sep⟩
  | op a p ih =>
    intro ts i r h
    have run : Parses p (k + 6) := ih k lim
    simp only [items, List.append_assoc] at h
    rw [items, List.length_append, ← Nat.add_assoc]
    cases a with
    | bind =>
      obtain ⟨b, hb, sep⟩ := Source.declaration (k := k) h
      obtain ⟨_, _, hy, hs, hr⟩ := run (fdrop_succ sep)
      exact ⟨_, _, .op .bind b hy, .stmt h stmtHead_let (by omega) hb sep hs, hr⟩
    | n | k =>
      simp only [GuardedLoops.Slots.kinds] at h
      obtain ⟨b, hb, _⟩ := Source.moveCursor (k := k + 3) _ h
      change (KL ts).drop i = .ident _ :: .equal :: .ident _ :: .semi :: _ at h
      have sep := fdrop_succ (fdrop_succ (fdrop_succ h))
      obtain ⟨_, _, hy, hs, hr⟩ := run (fdrop_succ sep)
      exact ⟨_, _, .op _ b hy, .stmt h ⟨by simp, by simp, rfl, rfl⟩ (by omega) hb sep hs, hr⟩
  | child q p iq ip =>
    intro ts i r h
    simp only [depth] at lim
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 3 := ⟨k - 3, by omega⟩
    simp only [items, List.append_assoc, List.cons_append] at h
    obtain ⟨bs, l, hq, next, hw⟩ := whileCursor q (iq u (by omega)) h
    obtain ⟨_, _, hp, hs, hr⟩ := ip (u + 3) (by omega) next
    obtain ⟨t, tail, eq, no, ne⟩ := first p r
    rw [eq] at next
    rw [items, List.length_append, List.length_append, List.length_cons,
      show header.length = 9 from rfl,
      show i + (9 + (items q).length + ((items p).length + 1)) =
        i + 9 + (items q).length + 1 + (items p).length by omega]
    exact ⟨_, _, .child l hq hp, .block h rfl (by omega) hw next no ne hs, hr⟩

theorem room (p : Plan) : 3 * depth p ≤ (items p).length := by
  induction p <;> simp only [depth, items, List.length_append, List.length_cons,
    show header.length = 9 from rfl] <;> omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
