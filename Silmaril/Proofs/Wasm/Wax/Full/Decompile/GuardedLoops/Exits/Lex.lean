module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Parse
import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Fragment.ParseProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem nameInj {i j} (eq : canonicalName i = canonicalName j) : i = j := by
  simpa [canonicalName] using congrArg (fun s : String => s.toList.length) eq

private def names : Nat → List String
  | 0 => []
  | d + 1 => canonicalName d :: names d

private theorem visible (d i : Nat) (h : i ≤ d) : Visible (canonicalName (d - i)) (names (d + 1)) i := by
  induction d generalizing i with
  | zero => have : i = 0 := by omega
            subst i; exact .here []
  | succ d ih =>
    cases i with
    | zero => exact .here _
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact .there (fun eq => by have := nameInj eq; omega) (ih i (by omega))

private theorem legal (d : Nat) : (PTok.ident (canonicalName d)).valid = true := by
  have initials : spellings.all (fun s => s.toList.head? != some 'X') = true := by decide
  have keyword : canonicalName d ∉ spellings := by
    intro mem
    have := List.all_eq_true.mp initials _ mem
    simp [canonicalName] at this
  simp [PTok.valid, keyword]
  simp [identText, canonicalName, show Identifier.asciiStart 'X' = true by decide,
    show Identifier.asciiCont 'X' = true by decide]

private theorem openingMap (d : Nat) : (openWords d).map PTok.full = opening (.ident (canonicalName d)) := by
  rfl

private theorem openValid (d : Nat) : InProfile (openWords d) = true := by
  have h := legal d
  unfold openWords InProfile
  generalize canonicalName d = x at *
  simp [quoteSafe, h]
  decide

private theorem branchValid (d : Nat) :
    InProfile [.word "br_if", .word "'", .ident (canonicalName d), .ident "k", .word ";"] = true := by
  have h := legal d
  unfold InProfile
  generalize canonicalName d = x at *
  simp [quoteSafe, h]
  decide

private theorem bodyScript (p : Tree) (d : Nat) (g : Scoped d p) :
    Lines (names d) p ((armWords d p).map PTok.full) := by
  induction p generalizing d with
  | step => exact .step
  | exit i =>
    cases d with
    | zero => exact (Nat.not_lt_zero _ g).elim
    | succ d => exact .exit rfl (visible d i (Nat.le_of_lt_succ g))
  | before i p ih =>
    cases d with
    | zero => exact (Nat.not_lt_zero _ g.1).elim
    | succ d => exact .before rfl (visible d i (Nat.le_of_lt_succ g.1)) g.2.1 (ih _ g.2.2)
  | op a p ih =>
    have hm : (GuardedLoops.Slots.words a).map PTok.full = GuardedLoops.Slots.kinds a := by cases a <;> decide
    simp only [armWords, List.map_append, hm]
    exact .op a (ih d g)
  | nest q p iq ip =>
    simp only [armWords, List.map_append, List.map_cons, openingMap]
    exact .nest rfl (iq (d + 1) g.1) (ip d g.2)
  | bare q p iq ip =>
    simp only [armWords, List.map_append, List.map_cons, show intro.map PTok.full = header by decide]
    exact .bare (iq d g.1) (ip d g.2)

private theorem valid (p : Tree) (d : Nat) (r : List PTok) (h : InProfile r = true) :
    InProfile (armWords d p ++ r) = true := by
  induction p generalizing d r with
  | step => exact h
  | exit i => exact join _ _ (branchValid _) h (by simp [armWords, branchWords])
  | before i p ih =>
    rw [armWords, List.append_assoc]
    exact join _ _ (branchValid _) (ih d r h) (by simp [branchWords])
  | op a p ih =>
    rw [armWords, List.append_assoc]
    exact join _ _ (by cases a <;> decide) (ih d r h) (by cases a <;> decide)
  | nest q p iq ip =>
    have rest := join [.word "}", .word "}"] _ (by decide) (ip d r h) (by decide)
    simp only [armWords, List.append_assoc, List.cons_append]
    exact join _ _ (openValid _) (iq (d + 1) _ rest) (by simp [openWords, intro, Source.head])
  | bare q p iq ip =>
    have rest := join [.word "}"] _ (by decide) (ip d r h) (by decide)
    simp only [armWords, List.append_assoc, List.cons_append]
    exact join _ _ (by decide) (iq d _ rest) (by decide)

theorem lexTree (w : Root) (p : Tree) (g : Scoped w.arity p) :
    ∃ ts, lexString (render p w) = .ok ts ∧ Script p (ts.toList.map (·.tok)) w := by
  cases w with
  | wrapped =>
    have ok := valid p 1 Source.closeWords (by decide)
    have head := join (Source.head.take 12 ++ openWords 0) _ (by decide) ok (by decide)
    obtain ⟨ts, h, eq⟩ := full_lex head
    refine ⟨ts, by simpa [render, program, bodyWords, List.append_assoc] using h,
      .ident (canonicalName 0), _, _, rfl, bodyScript p 1 g, ?_⟩
    have a : (Source.head.take 12).map PTok.full = Source.beginKinds.take 12 := by decide
    have b : Source.closeWords.map PTok.full ++ [.eof] = Source.closeKinds := by decide
    simp only [eq, List.map_append, List.append_assoc, openingMap, a, b]
  | bare =>
    have ok := valid p 0 (Source.closeWords.drop 1) (by decide)
    have head := join (Source.head.take 12 ++ intro) _ (by decide) ok (by decide)
    obtain ⟨ts, h, eq⟩ := full_lex head
    refine ⟨ts, by simpa [render, program, List.append_assoc] using h, _, bodyScript p 0 g, ?_⟩
    have a : (Source.head.take 12 ++ intro).map PTok.full = Source.beginKinds.take 12 ++ header := by decide
    have b : (Source.closeWords.drop 1).map PTok.full ++ [.eof] = Source.closeKinds.drop 1 := by decide
    rw [eq, List.map_append, a, List.map_append]
    simp only [List.append_assoc, b]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
