module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Parse.Infix

private abbrev St := Instr Loc × Kind

/-- Infer the actual loop body by unifying the unfolded production with the
range loop below. The subtype equality is checked by reflexivity; no copy of
the other expression branches or dependency on a renderer is needed. -/
private def tailLoop (ts : Array LToken) (n p s : Nat) :
    {body : Nat → St → P (ForInStep St) // ∀ lhs k, exprTail ts (n+1) p false s lhs k =
      (forIn [:ts.size+1] (lhs,k) body >>= fun a => pure (a.1,a.2))} := by
  apply Subtype.mk
  intro lhs k
  simp only [exprTail]
  rfl

private def etBody (ts : Array LToken) (n p s : Nat) := (tailLoop ts n p s).val

private theorem exprTail_eq (ts : Array LToken) (n p s : Nat) (lhs : Instr Loc) (k : Kind) :
    exprTail ts (n+1) p false s lhs k =
      (forIn (List.range' 0 (ts.size+1)) (lhs,k) (etBody ts n p s) >>= fun a => pure (a.1,a.2)) := by
  rw [(tailLoop ts n p s).property, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size, etBody]

private def frun {α : Type} (m : P α) (i : Nat) := m.run i

private theorem frun_bind {α β : Type} (m : P α) (f : α → P β) (i : Nat) :
    frun (m >>= f) i = match frun m i with
      | .ok (a,j) => frun (f a) j
      | .error e => .error e := by
  simp only [frun, StateT.run, bind, StateT.bind, Except.bind]
  cases m i <;> rfl

private theorem frun_pure {α : Type} (a : α) (i : Nat) : frun (pure a) i = .ok (a,i) := rfl

variable {ts : Array LToken} {i j k p q n s : Nat} {l m : Loc} {t : Token} {o : BinOp}
  {x y : Instr Loc}

private theorem classify (h : Op t q o) : binOpOf? t = some (q,o) := by cases h <;> rfl
private theorem lower (h : Op t q o) : 4 ≤ q := by cases h <;> decide
private theorem noOp (h : End t) : binOpOf? t = none := by cases h <;> rfl

private inductive Boundary (ts : Array LToken) (i p : Nat) : Prop where
  | end_ {t : Token} {l : Loc} : ts[i]? = some ⟨t,l⟩ → End t → Boundary ts i p
  | op {t : Token} {l : Loc} {q : Nat} {o : BinOp} : ts[i]? = some ⟨t,l⟩ → Op t q o → q < p → Boundary ts i p

private theorem Boundary.weaken (h : Boundary ts i p) (hp : p ≤ q) : Boundary ts i q := by
  cases h with
  | end_ ht he => exact .end_ ht he
  | op ht ho hl => exact .op ht ho (by omega)

private theorem inc (i : Nat) : frun (modify (· + 1)) i = .ok ((), i+1) := rfl
private theorem getPos (i : Nat) : frun get i = .ok (i,i) := rfl

private theorem at0 {a : LToken} (h : ts[i]? = some a) : frun (peekAt ts 0) i = .ok (a,i) := by
  simp only [peekAt, frun_bind, getPos, Nat.add_zero, h, frun_pure]

private theorem bounds (g : Tree ts i j q l x) : i < j ∧ j ≤ ts.size := by
  induction g with
  | int h | name h => have := (Array.getElem?_eq_some_iff.mp h).1; omega
  | bin => omega

private theorem last (g : Tree ts i j q l x) : frun (lastStop ts) j = .ok (l.stop,j) := by
  induction g with
  | int h | name h => simp [lastStop, frun_bind, getPos, h, frun_pure]
  | bin => assumption

private theorem stop (h : Boundary ts i p) (a : Nat) :
    frun (etBody ts n p s a (x,.plain)) i = .ok (.done (x,.plain),i) := by
  cases h with
  | end_ ht he =>
    simp only [etBody, tailLoop, frun_bind, at0 ht, noOp he]
    cases he <;> rfl
  | op ht ho hl => simp only [etBody, tailLoop, frun_bind, at0 ht, classify ho, hl, ↓reduceIte, frun_pure]

private theorem step (ht : ts[k]? = some ⟨t,m⟩) (ho : Op t q o) (hp : p ≤ q)
    (rhs : frun (expr ts n (q+1) false) (k+1) = .ok ((y,.plain),j))
    (endPos : frun (lastStop ts) j = .ok (l.stop,j))
    (safe : q = 4 → Boundary ts j 4) (a : Nat) :
    frun (etBody ts n p s a (x,.plain)) k =
      .ok (.yield (.ofDesc (.binOp ⟨o,m⟩ x y) ⟨s,l.stop⟩,.plain),j) := by
  simp only [etBody, tailLoop, frun_bind, at0 ht, classify ho, show ¬ q < p by omega, ↓reduceIte,
    advance, inc, frun_pure, rhs, spanFrom, endPos, beq_iff_eq]
  by_cases hq : q = 4
  · cases safe hq with
    | end_ ht he => simp [hq, peek, frun_bind, at0 ht, frun_pure, noOp he, mkI]
    | op _ hop hl => have := lower hop; omega
  · simp [hq, frun_pure, mkI]

/-- Run to a tree on the left spine without stopping the production loop.
Keep at least one iteration for the following operator or delimiter. -/
private def Prefix (ts : Array LToken) (n p i j s : Nat) (x : Instr Loc) : Prop :=
  frun (startPos ts) i = .ok (s,i) ∧ ∃ leaf : Instr Loc,
    frun (operand ts (n+1)) i = .ok ((leaf,.plain),i+1) ∧
    ∀ L : List Nat, j-i ≤ L.length → ∃ R : List Nat, L.length+1 ≤ R.length+(j-i) ∧
      frun (forIn L (leaf,Kind.plain) (etBody ts n p s)) (i+1) =
        frun (forIn R (x,Kind.plain) (etBody ts n p s)) j

private theorem Prefix.run (h : Prefix ts n p i j s x) (bound : j ≤ ts.size) :
    ∃ a R, frun (expr ts (n+2) p false) i =
      frun (forIn (a :: R) (x,Kind.plain) (etBody ts n p s)) j := by
  obtain ⟨hs,leaf,hl,hloop⟩ := h
  obtain ⟨R,hlen,hr⟩ := hloop (List.range' 0 (ts.size+1)) (by simp; omega)
  cases R with
  | nil => simp at hlen; omega
  | cons a R =>
    refine ⟨a,R,?_⟩
    simp only [expr, frun_bind, hs, hl, exprTail_eq, hr, frun_pure]
    cases frun (forIn (a :: R) (x,Kind.plain) (etBody ts n p s)) j <;> rfl

private theorem Prefix.finish (h : Prefix ts n p i j s x) (bound : j ≤ ts.size)
    (boundary : Boundary ts j p) : frun (expr ts (n+2) p false) i = .ok ((x,.plain),j) := by
  obtain ⟨a,R,hr⟩ := h.run bound
  rw [hr, List.forIn_cons, frun_bind, stop boundary]; rfl

private theorem nameOperand {v : String} (ht : ts[i]? = some ⟨.ident v,l⟩)
    (after : Boundary ts (i+1) p) :
    frun (operand ts (n+1)) i = .ok ((.ofDesc (.get ⟨v,l⟩) l,.plain),i+1) := by
  simp only [operand, startPos, ident, advance, frun_bind, frun_pure, at0 ht, inc, peek]
  cases after with
  | end_ h he => simp only [at0 h]; cases he <;> rfl
  | op h ho _ => simp only [at0 h]; cases ho <;> rfl

private def limit (q : Nat) := if q = 4 then 4 else q+1

private theorem prefixTree (g : Tree ts i j q l x) (hp : p ≤ q)
    (after : Boundary ts j (limit q)) (size : 2*(j-i) ≤ n) : Prefix ts n p i j l.start x := by
  induction g generalizing p n with
  | int ht =>
    refine ⟨by simp only [startPos, frun_bind, at0 ht, frun_pure], _, ?_, fun L _ => ⟨L,by omega,rfl⟩⟩
    simp only [operand, startPos, advance, frun_bind, frun_pure, at0 ht, inc, mkI]
  | name ht =>
    exact ⟨by simp only [startPos, frun_bind, at0 ht, frun_pure], _, nameOperand ht after,
      fun L _ => ⟨L,by omega,rfl⟩⟩
  | @bin i k j a b q l r x y t o m left ht ho right ha hcmp hb ihl ihr =>
    have leftBound := bounds left
    have rightBound := bounds right
    have hq := lower ho
    have follow : Boundary ts k (limit a) := .op ht ho (by unfold limit; split <;> omega)
    obtain ⟨hs, leaf, hl, loop⟩ := ihl (p := p) (n := n) (by omega) follow (by omega)
    have done : Boundary ts j (q+1) := after.weaken (by unfold limit; split <;> omega)
    have rhs := (ihr (p := q+1) (n := n-2) (by omega)
      (done.weaken (by unfold limit; split <;> omega)) (by omega)).finish rightBound.2 done
    rw [show n-2+2 = n by omega] at rhs
    refine ⟨hs,leaf,hl,?_⟩
    intro L hL
    obtain ⟨R,hlen,hr⟩ := loop L (by omega)
    cases R with
    | nil => simp at hlen; omega
    | cons a R =>
      refine ⟨R, by simp only [List.length_cons] at hlen; omega, ?_⟩
      have safe : q = 4 → Boundary ts j 4 := by intro eq; simpa [limit,eq] using after
      rw [hr, List.forIn_cons, frun_bind, step ht ho hp rhs (last right) safe]

/-- Internal allowance for embedding the expression in enclosing productions. -/
public theorem completeAt (g : Tree ts i j q l x) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (budget : 2*(j-i)+2 ≤ n) : (expr ts n 0 false).run i = .ok ((x,.plain),j) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  have h := prefixTree (p := 0) (n := d) g (by omega) (.end_ ht he) (by omega)
  exact h.finish (bounds g).2 (.end_ ht he)

public theorem complete (g : Tree ts i j q l x) (ht : ts[j]? = some ⟨t,m⟩) (he : End t) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok ((x,.plain),j) := by
  exact completeAt g ht he (by have := bounds g; omega)

public theorem chained {a b : Nat} {r e : Loc} {u : Token} {v : BinOp}
    (left : Tree ts i k a l x) (ha : 4 < a) (ht : ts[k]? = some ⟨t,m⟩) (ho : Op t 4 o)
    (right : Tree ts (k+1) j b r y) (hb : 4 < b) (hu : ts[j]? = some ⟨u,e⟩) (hv : Op u 4 v) :
    (expr ts (64*(ts.size+1)) 0 false).run i =
      .error ⟨e,"Comparison operators are not associative; add parentheses."⟩ := by
  have hl := bounds left
  have hr := bounds right
  have lhs := prefixTree (p := 0) (n := 64*ts.size+62) left (by omega)
    (.op ht ho (by unfold limit; split <;> omega)) (by omega)
  obtain ⟨a,R,hloop⟩ := lhs.run hl.2
  have rhs := (prefixTree (p := 5) (n := 64*ts.size+60) right (by omega)
    (.op hu hv (by unfold limit; split <;> omega)) (by omega)).finish hr.2 (.op hu hv (by omega))
  rw [show 64*ts.size+60+2 = 64*ts.size+62 by omega] at rhs
  change frun (expr ts _ 0 false) i = _
  rw [show 64*(ts.size+1) = 64*ts.size+62+2 by omega, hloop, List.forIn_cons, frun_bind]
  simp only [etBody, tailLoop, frun_bind, at0 ht, classify ho, Nat.not_lt_zero, ↓reduceIte,
    advance, inc, frun_pure, rhs, spanFrom, last right, beq_self_eq_true, peek, at0 hu,
    classify hv, failHere]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix
