module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Cursor

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Parse Fragment.ParseGrammar.Proofs.GL Param.StmtListParse Param.StmtBlockParse

private theorem first {ns p body} (s : Lines ns p body) (r : List Token) :
    ∃ t tail, body ++ .rbrace :: r = t :: tail ∧ continuesOnly t = false ∧ t ≠ .semi := by
  cases s with
  | op a _ => cases a <;> exact ⟨_, _, rfl, rfl, by simp⟩
  | step | exit | before | bare | nest => exact ⟨_, _, rfl, rfl, by simp⟩

theorem sequence {ns p body} (s : Lines ns p body) (k : Nat) (lim : 6 * depth p.layout ≤ k) :
    Parses ns p body (k + 6) := by
  induction s generalizing k with
  | step => exact fun h => ⟨_, _, .step, .nil _, h⟩
  | exit ok v =>
    intro ts i r h
    obtain ⟨z, hz⟩ := exitCursor ok (k := k) h
    have sep := fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h)))
    exact ⟨_, _, .exit z v, .stmt h ⟨by simp, by simp, rfl, rfl⟩ (by omega) hz sep (.nil _), fdrop_succ sep⟩
  | @before ns i v x p rest ok vis ne _ ih =>
    intro ts j r h
    obtain ⟨z, hz⟩ := exitCursor ok (k := k) h
    have sep := fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h)))
    obtain ⟨_, _, hp, hs, hr⟩ := ih k lim (fdrop_succ sep)
    rw [show j + (Token.brIf :: .quote :: v :: .ident "k" :: .semi :: rest).length =
      j + 5 + rest.length by simp; omega]
    exact ⟨_, _, .before z vis ne hp, .stmt h ⟨by simp, by simp, rfl, rfl⟩ (by omega) hz sep hs, hr⟩
  | @op ns p rest a _ ih =>
    intro ts i r h
    have run : Parses ns p rest (k + 6) := ih k lim
    simp only [List.append_assoc] at h
    rw [List.length_append, ← Nat.add_assoc]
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
  | @nest ns q p inner rest v x ok sq sp iq ip =>
    intro ts i r h
    simp only [Tree.layout, depth] at lim
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 6 := ⟨k - 6, by omega⟩
    simp only [List.append_assoc, List.cons_append] at h
    obtain ⟨bs, z, l, hq, next, hw⟩ := scopeCursor ok (iq u (by omega)) h
    obtain ⟨_, _, hp, hs, hr⟩ := ip (u + 6) (by omega) next
    obtain ⟨t, tail, eq, no, ne⟩ := first sp r
    rw [eq] at next
    have count : i + (opening v ++ inner ++ .rbrace :: .rbrace :: rest).length =
        i + 14 + inner.length + 2 + rest.length := by
      simp only [List.length_append, List.length_cons, show (opening v).length = 14 from rfl]
      omega
    rw [count]
    exact ⟨_, _, .nest x z l hq hp, .block h rfl (by omega) hw next no ne hs, hr⟩
  | @bare ns q p inner rest sq sp iq ip =>
    intro ts i r h
    simp only [Tree.layout, depth] at lim
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 3 := ⟨k - 3, by omega⟩
    simp only [List.append_assoc, List.cons_append] at h
    obtain ⟨bs, l, hq, next, hw⟩ := bareCursor (iq u (by omega)) h
    obtain ⟨_, _, hp, hs, hr⟩ := ip (u + 3) (by omega) next
    obtain ⟨t, tail, eq, no, ne⟩ := first sp r
    rw [eq] at next
    have count : i + (header ++ inner ++ .rbrace :: rest).length =
        i + 9 + inner.length + 1 + rest.length := by
      simp only [List.length_append, List.length_cons, show header.length = 9 from rfl]
      omega
    rw [count]
    exact ⟨_, _, .bare l hq hp, .block h rfl (by omega) hw next no ne hs, hr⟩

theorem tokenBound {ns p body} (s : Lines ns p body) : 6 * depth p.layout ≤ body.length := by
  have len (v : Token) : (opening v).length = 14 := rfl
  induction s <;> simp only [Tree.layout, depth, List.length_append, List.length_cons, len, show header.length = 9 from rfl] <;> omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
