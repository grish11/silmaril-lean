module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Loop

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Parse.Infix

open Nat (min_eq_right min_eq_left)

variable {ts : Array LToken} {i j a q : Nat} {l m : Loc} {t : Token} {o : BinOp} {x : Instr Loc}

private theorem atom (h : Atom ts i) : ∃ l x, Tree ts i (i+1) 11 l x := by
  cases h with
  | int ht => exact ⟨_,_,.int ht⟩
  | name ht => exact ⟨_,_,.name ht⟩

/-- Grammar-only extension: append at the root or insert on the right spine.
This construction does not inspect the parser or use its recursion scheme. -/
private theorem extend (g : Tree ts i j a l x) (ht : ts[j]? = some ⟨t,m⟩)
    (ho : Op t q o) (hy : Atom ts (j+1)) (ok : q = 4 → a ≠ 4) :
    ∃ l' x', Tree ts i (j+2) (min a q) l' x' := by
  have opRange : 4 ≤ q ∧ q < 11 := by cases ho <;> decide
  induction g with
  | int h =>
    obtain ⟨_,_,y⟩ := atom hy
    rw [min_eq_right (by omega)]
    exact ⟨_,_,.bin (.int h) ht ho y (by omega) (by omega) (by omega)⟩
  | name h =>
    obtain ⟨_,_,y⟩ := atom hy
    rw [min_eq_right (by omega)]
    exact ⟨_,_,.bin (.name h) ht ho y (by omega) (by omega) (by omega)⟩
  | @bin i k j b c a l r x y u v e left hu hv right hb hcmp hc _ ihr =>
    by_cases ha : q ≤ a
    · obtain ⟨_,_,z⟩ := atom hy
      rw [min_eq_right ha]
      exact ⟨_,_,.bin (.bin left hu hv right hb hcmp hc) ht ho z ha (by omega) (by omega)⟩
    · have lower : 4 ≤ a := by cases hv <;> decide
      obtain ⟨_,_,z⟩ := ihr ht hy (by omega)
      rw [min_eq_left (by omega)]
      exact ⟨_,_,.bin left hu hv z hb hcmp (by omega)⟩

private theorem classifyFlat (h : Flat ts i j) :
    (∃ q l x, Tree ts i j q l x) ∨ ∃ e, (expr ts (64*(ts.size+1)) 0 false).run i = .error e := by
  induction h with
  | first h => obtain ⟨l,x,g⟩ := atom h; exact .inl ⟨11,l,x,g⟩
  | @more k t m q o _ ht ho hy ih =>
    rcases ih with ⟨a,l,x,g⟩ | err
    · by_cases bad : q = 4 ∧ a = 4
      · obtain ⟨rfl,rfl⟩ := bad
        cases g with
        | bin left hu hv right _ hcmp hr =>
          exact .inr ⟨_, chained left (hcmp rfl) hu hv right hr ht ho⟩
      · obtain ⟨l',x',g'⟩ := extend g ht ho hy (by omega)
        exact .inl ⟨_,l',x',g'⟩
    · exact .inr err

public theorem parse_iff (flat : Flat ts i j) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (result : (Instr Loc × Kind) × Nat) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok result ↔
      ∃ q l x, Tree ts i j q l x ∧ result = ((x,.plain),j) := by
  constructor
  · intro h
    rcases classifyFlat flat with ⟨q,l,x,g⟩ | ⟨_,err⟩
    · exact ⟨q,l,x,g,Except.ok.inj (h.symm.trans (complete g ht he))⟩
    · rw [err] at h; cases h
  · rintro ⟨_,_,_,g,rfl⟩; exact complete g ht he

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix
