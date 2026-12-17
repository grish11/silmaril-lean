module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Structural

/-! Deposits for locks and completed children in the heap cycle test. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "W" => Heap 𝔸
local notation "K" => Tok 𝔸 (ThrModel.Fml (thr 𝔸))
local notation "V" => Owned 𝔸
local notation "Rsrc" => Part 𝔸 W (ThrModel.Fml (thr 𝔸))

inductive Kind where
  | lock (held : Bool)
  | handle

def token (k : Kind) (a : 𝔸) (R : (T).Fml) : V :=
  match k with
  | .lock b => (cell W a (LCell.full b R), .none)
  | .handle => (hdl W a R, .none)

def flag (b : Bool) : Val 𝔸 := .num b.toNat

def marker (k : Kind) (a : 𝔸) : V :=
  match k with
  | .lock b => stPart T (Heap.single a (flag b))
  | .handle => emp

def contents (k : Kind) (R : (T).Fml) : Set V :=
  match k with
  | .lock true => {emp}
  | _ => liftP ((T).sem R)

def depositSet (k : Kind) (a : 𝔸) (R : (T).Fml) : Set V :=
  star {marker k a} (contents k R)

/-- The reserve owns the flag cell of every lock, the invariant of every
free lock, and the postcondition of every completed child. -/
inductive Reserve : V → K → Prop
  | nil : Reserve emp emp
  | add {v v' p : V} {u u' : K} {k : Kind} {a : 𝔸} {R : (T).Fml} :
      Reserve v u → p ∈ depositSet k a R → Join v p v' → Join u (token k a R).1.2 u' → Reserve v' u'

def Backed (k : Kind) (a : 𝔸) (R : (T).Fml) (v : V) (u : K) :=
  ∃ v' u' p, Reserve v' u' ∧ p ∈ depositSet k a R ∧ Join v' p v ∧ Join u' (token k a R).1.2 u

variable {v v' p : Owned 𝔸} {u u' : Tok 𝔸 (thr 𝔸).Fml} {k l : Kind} {a b : 𝔸}
  {R S : (thr 𝔸).Fml}

theorem Backed.add (i : Backed k a R v u) (hp : p ∈ depositSet l b S)
    (j : Join v p v') (t : Join u (token l b S).1.2 u') : Backed k a R v' u' := by
  obtain ⟨y, z, q, m, n, x, w⟩ := i
  obtain ⟨d, h, f⟩ := join_assoc (join_comm x) j
  obtain ⟨c, g, r⟩ := join_assoc (join_comm w) t
  exact ⟨d, c, q, .add m hp h g, n, join_comm f, join_comm r⟩

theorem Reserve.handle (h : Reserve v u) (e : u.1.val a = some ⟨R⟩) : Backed .handle a R v u := by
  induction h with
  | nil => cases e
  | @add v v' p u u' k b S h hp j t ih =>
    cases k with
    | lock s => exact (ih ((join_func t.1 (join_emp u.1)) ▸ e)).add hp j t
    | handle =>
      have l : Join (emp, u) (hdl W b S) ((emp, u') : Rsrc) := ⟨join_emp _, t⟩
      by_cases ab : a = b
      · subst b
        have f := hdl_sub (Sub.of_join_right l)
        have : S = R := by injection (Option.some.inj (f.symm.trans e))
        subst S
        exact ⟨v, u, p, h, hp, j, t⟩
      · have f := FMap.join_val_right_none t.1 (FMap.val_single_of_ne ab _)
        exact (ih (f.symm.trans e)).add hp j t

theorem Reserve.lock (h : Reserve v u) {c : LCell (thr 𝔸).Fml} (e : u.2.1.val a = some c) :
    c = LCell.full c.held c.fml ∧ Backed (.lock c.held) a c.fml v u := by
  induction h with
  | nil => cases e
  | @add v v' p u u' k b S h hp j t ih =>
    cases k with
    | handle =>
      obtain ⟨m, n⟩ := ih ((join_func t.2 (join_emp u.2)) ▸ e)
      exact ⟨m, n.add hp j t⟩
    | lock s =>
      have l : Join (emp, u) (cell W b (LCell.full s S)) ((emp, u') : Rsrc) := ⟨join_emp _, t⟩
      by_cases ab : a = b
      · subst b
        have f := cell_full_sub (Sub.of_join_right l)
        obtain rfl := Option.some.inj (e.symm.trans f)
        exact ⟨rfl, v, u, p, h, hp, j, t⟩
      · obtain ⟨m, n⟩ := ih ((join_cell_val_of_ne l ab).symm.trans e)
        exact ⟨m, n.add hp j t⟩

theorem Reserve.none (h : Reserve v u) : v.2 = .none := by
  induction h with
  | nil => rfl
  | @add v v' p u u' k a R h hp j t ih =>
    obtain ⟨_, q, rfl, hq, e⟩ := hp
    have eq : q.2 = .none := by
      cases k with
      | handle => exact hq.2
      | lock s => cases s <;> first | exact hq.2 | exact congrArg Prod.snd hq
    have markerNone : (marker k a).2 = .none := by cases k <;> rfl
    exact (join_func j.2 (ih.symm ▸ Obs.join_none_left _)).trans
      ((join_func e.2 (markerNone.symm ▸ Obs.join_none_left _)).trans eq)

end SSA.HeapTest.Locks
