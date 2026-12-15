module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Syntax

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Proofs
open Vex
open Codec (Layout State)
open Raw (Block)
variable (m : Mode) (l : Layout) (tys : List Nat)

private theorem straightRun (xs : List Raw.Stmt) (ok : xs.all straight)
    (g : Guest) (s : State) :
    (∃ e, ∀ ys, execStmts m l tys (xs ++ ys) g [] s = .error e) ∨
    (∃ h t, ∀ ys, execStmts m l tys (xs ++ ys) g [] s = execStmts m l tys ys h [] t) := by
  induction xs generalizing g s with
  | nil => exact .inr ⟨g,s,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases x <;> simp [straight] at ok
    case mark a n d =>
      simp only [List.cons_append, execStmts]
      split
      · exact .inl ⟨_,fun _ => rfl⟩
      · exact ih (List.all_eq_true.mpr ok) g s
    case put off expr =>
      simp only [List.cons_append, execStmts, beq_iff_eq, ok.1, ↓reduceIte]
      cases evalExpr m l g [] s expr with
      | error e => exact .inl ⟨e,fun _ => rfl⟩
      | ok v =>
        obtain ⟨w,v,t⟩ := v
        simp only [bind, Except.bind]
        cases g.write off w v with
        | error e => exact .inl ⟨e,fun _ => rfl⟩
        | ok h => exact ih (List.all_eq_true.mpr ok.2) h t

private theorem splitRun (pc a z : Nat) (xs ys : List Raw.Stmt)
    (ok : xs.all straight) (ha : a < bitMod 64) (hz : z < bitMod 64)
    (g : Guest) (s : State) :
    let orig := execBlock m l (boring pc tys (xs ++ sync a :: ys) z) g s
    let pre := execBlock m l (boring pc tys (xs ++ [sync a]) a) g s
    pre = orig ∨ ∃ h t, pre = .ok (.next a h t) ∧
      execBlock m l (boring a tys ys z) h t = orig := by
  rcases straightRun m l tys xs ok g s with ⟨e,err⟩ | ⟨h,t,run⟩
  · left
    simp [execBlock, boring, offRIP, ha, hz, err, bind, Except.bind]
  · right
    refine ⟨{ h with rip := a }, t, ?_, ?_⟩ <;>
      simp [execBlock, boring, offRIP, ha, hz, run, sync, execStmts, bind, Except.bind]

private theorem setRun (pc a v : Nat) (xs : List Raw.Stmt)
    (ok : xs.all straight) (hz : a+1 < bitMod 64) (hv : v < bitMod 64)
    (g : Guest) (s : State) :
    let orig := execBlock m l (boring pc [] (xs ++ setBody a v) (a+1)) g s
    let pre := execBlock m l (boring pc [] xs a) g s
    pre = orig ∨ ∃ h t, pre = .ok (.next a h t) ∧
      execBlock m l (boring a [] (setBody a v) (a+1)) h t = orig := by
  have ha : a < bitMod 64 := by omega
  rcases straightRun m l [] xs ok g s with ⟨e,err⟩ | ⟨h,t,run⟩
  · left
    have stop := err []
    rw [List.append_nil] at stop
    simp [execBlock, boring, offRIP, ha, hz, err, stop, bind, Except.bind]
  · right
    have stop := run []
    rw [List.append_nil] at stop
    refine ⟨{ h with rip := a }, t, ?_, ?_⟩
    · simp [execBlock, boring, offRIP, ha, stop, execStmts, bind, Except.bind]
    · simp +decide [execBlock, boring, hz, run, setBody, execStmts, evalExpr,
        Nat.not_le.mpr hz, hv, Guest.write, bind, Except.bind]

theorem checkedRound {src dst : List Block} (ok : checkRound src dst) :
    Compatible m l src dst := by
  intro pc g s
  have covered (bs : List Block) (sub : ∀ x ∈ bs, x ∈ src ++ dst)
      (b : Block) (hb : lookup bs pc = some b) : checkAt src dst pc := by
    have mem := List.mem_of_find?_eq_some hb
    have pred := List.find?_some hb
    have addr : b.address = pc := eq_of_beq pred
    rw [← addr]
    exact List.all_eq_true.mp ok b (sub b mem)
  have atPC : checkAt src dst pc := by
    cases hs : lookup src pc with
    | some b => exact covered src (by simp +contextual) b hs
    | none =>
      cases hd : lookup dst pc with
      | some p => exact covered dst (by simp +contextual) p hd
      | none => simp [checkAt, hs, hd]
  unfold checkAt lookup at atPC
  unfold step
  cases hs : src.find? (·.address == pc) <;>
    cases hd : dst.find? (·.address == pc) <;> simp [hs,hd] at atPC
  · exact .inl rfl
  rename_i b p
  rcases atPC with eq | more
  · subst p; exact .inl rfl
  cases ht : dst.find? (·.address == target p) with
  | none => simp [ht] at more
  | some t =>
    simp only [ht, Option.any, Bool.or_eq_true] at more
    have run : execBlock m l p g s = execBlock m l b g s ∨
        ∃ u v, execBlock m l p g s = .ok (.next (target p) u v) ∧
          execBlock m l t u v = execBlock m l b g s := by
      rcases more with syncOK | constOK
      · simp only [splitOK, Bool.and_eq_true, decide_eq_true_eq] at syncOK
        obtain ⟨ok,ha,hz,hp,ht',hb⟩ := syncOK
        have run := splitRun m l t.types b.address (target p) (target t)
          p.statements.dropLast t.statements ok ha hz g s
        rw [← hp, ← ht', ← hb] at run
        exact run
      · simp only [setSplitOK, Bool.and_eq_true, decide_eq_true_eq] at constOK
        obtain ⟨ok,hz,hv,hp,ht',hb⟩ := constOK
        have run := setRun m l b.address (target p) _ p.statements ok hz hv g s
        rw [← hp, ← ht', ← hb] at run
        exact run
    rcases run with eq | ⟨u,v,e,r⟩
    · exact .inl eq
    · exact .inr ⟨target p,u,v,e,by rw [ht]; exact r⟩

theorem checked {n : Nat} {bs : List Block} (ok : checkRounds n bs) :
    Certified m l n bs := by
  induction n generalizing bs with
  | zero => trivial
  | succ n ih =>
    simp only [checkRounds, Bool.and_eq_true] at ok
    exact ⟨checkedRound m l ok.1, ih ok.2⟩

theorem acceptsSplit (pc a z : Nat) (xs ys : List Raw.Stmt)
    (ok : xs.all straight) (ha : a < bitMod 64) (hz : z < bitMod 64) :
    splitOK (boring pc tys (xs ++ sync a :: ys) z)
      (boring pc tys (xs ++ [sync a]) a) (boring a tys ys z) := by
  simp [splitOK, boring, target, ok, ha, hz]

theorem acceptsRound (pc a z : Nat) (xs ys : List Raw.Stmt) (rest : List Block)
    (ne : pc ≠ a) (ok : xs.all straight) (ha : a < bitMod 64) (hz : z < bitMod 64) :
    let tail := boring a tys ys z :: rest
    checkRound (boring pc tys (xs ++ sync a :: ys) z :: tail)
      (boring pc tys (xs ++ [sync a]) a :: tail) := by
  apply List.all_eq_true.mpr
  intro b _
  have split := acceptsSplit tys pc a z xs ys ok ha hz
  by_cases e : pc = b.address
  · simp [checkAt, lookup, boring, target, ← e, ne] at split ⊢
    exact Or.inr (Or.inl split)
  · have skip (body : List Raw.Stmt) (dest : Nat) (tail : List Block) :
        lookup (boring pc tys body dest :: tail) b.address = lookup tail b.address := by
      simp [lookup, boring, e]
    unfold checkAt
    rw [skip, skip]
    cases lookup (boring a tys ys z :: rest) b.address <;> simp
