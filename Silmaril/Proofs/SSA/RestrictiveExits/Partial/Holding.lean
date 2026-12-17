module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Transfer

/-! Fractional access and shared obligations in the cycle test. -/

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

local infixl:70 " ⋆ " => SepAlg.star

def share (a : 𝔸) (c : LCell (T).Fml) (o : Obs) : V := (cell W a c, o)

def portion (a : 𝔸) (c : LCell (T).Fml) (o : Obs) : V :=
  ((Heap.single a (flag c.held), (cell W a c).2), o)

theorem partition (a : 𝔸) (c : LCell (T).Fml) (o : Obs) :
    Join (marker (.lock c.held) a) (share a c o) (portion a c o) :=
  ⟨⟨join_emp _, join_comm (join_emp _)⟩, Obs.join_none_left _⟩

variable {D : World 𝔸} {v w : Owned 𝔸} {U : Set (Owned 𝔸)} {a : 𝔸}
  {c : LCell (thr 𝔸).Fml} {o : Obs}

theorem position (h : Accounted D w ({share a c o} ⋆ U)) :
    ∃ b, w.1.2.2.1.val a = some (LCell.full b c.fml) ∧ w.1.1.val a = some (flag b) ∧
      (c.held = true → b = true) := by
  obtain ⟨_, v, r, _, _, ⟨_, _, rfl, _, j⟩, rfl, i⟩ := h
  have t := (Sub.of_join_left j.1).trans (Sub.of_join_left i.1)
  obtain ⟨cz, e, _⟩ := cell_sub t
  obtain ⟨f, _, _, _, _, ⟨_, _, rfl, _, q⟩, n, _⟩ := r.lock e
  rw [f] at e
  obtain ⟨m, s⟩ := cell_sub_full t e
  obtain ⟨_, g⟩ := ((Sub.of_join_left q).trans (Sub.of_join_right n)).trans (Sub.of_join_right i)
  exact ⟨_, m.symm ▸ e, (of_join_single g.1.1).1, s⟩

omit [Infinite 𝔸] [DecidableEq 𝔸] in
theorem flag_inj {b d : Bool} (h : flag (𝔸 := 𝔸) b = flag d) : b = d := by
  cases b <;> cases d <;> first | rfl | cases h

private theorem known_portion (i : D.Knows (portion a c o)) (b : Bool) (t : Obs) :
    D.Knows (portion a (c.setHeld b) t) := by
  have r := known_part (join_comm (partition a c o)) i
  rw [World.Knows, share, supp_prod, Obs.supp_eq, Finset.union_empty, supp_cell] at r
  apply known_union (partition ..)
  · exact known_part (combines (.lock b) a c.fml)
      (known_reserved (r (Finset.mem_insert_self ..)) (fun _ x => r (Finset.mem_insert_of_mem x)) _)
  · rw [World.Knows, share, supp_prod, Obs.supp_eq, Finset.union_empty, supp_cell]
    exact r

/-- Flip the whole cell using the caller’s share and the physical flag.
The remainder, including any other shares, does not change. -/
theorem Accounted.flip (h : Accounted D w ({share a c o} ⋆ (contents (.lock (!c.held)) c.fml ⋆ U)))
    (hc : w.1.1.val a = some (flag c.held)) (ho : o ≠ .none) (t : Obs) :
    ∃ w' : V, w'.1.1 = w.1.1.set a (flag (!c.held)) ∧
      Accounted D w' ({share a (c.setHeld (!c.held)) t} ⋆ (contents (.lock c.held) c.fml ⋆ U)) := by
  obtain ⟨b, e, x, _⟩ := position h
  obtain rfl := flag_inj (Option.some.inj (x.symm.trans hc))
  obtain ⟨m, v, g, n⟩ := h
  obtain ⟨u, z, p, r, ⟨_, q, rfl, iq, l⟩, j, f⟩ := (g.lock e).2
  let d := c.setHeld (!c.held)
  have mix : {share a c o} ⋆ (contents (.lock (!c.held)) c.fml ⋆ U) ⋆ {v} =
      ({q} ⋆ U ⋆ {u} ⋆ contents (.lock (!c.held)) c.fml) ⋆ {portion a c o} := by
    rw [← united j, ← united l, ← united (partition ..)]
    ac_rfl
  rw [mix] at n
  obtain ⟨y, _, hy, rfl, a'⟩ := n
  have flipTok (z : K) (c' : LCell (T).Fml) (j : Join z (cell W a c').2 w.1.2)
      (ec : c'.held = c.held) :
      Join z (cell W a (c'.setHeld (!c.held))).2
        (w.1.2.1, w.1.2.2.1.insert a (LCell.full (!c.held) c.fml), w.1.2.2.2) := by
    have l : Join (emp, z) (cell W a c') ((emp, w.1.2) : Rsrc) := ⟨join_emp _, j⟩
    exact (cell_flip l e (by cases p : c.held <;> simp [ec, p]) (!c.held)).2
  let w' : V := ((w.1.1.set a (flag (!c.held)),
    w.1.2.1, w.1.2.2.1.insert a (LCell.full (!c.held) c.fml), w.1.2.2.2), t)
  have nj : Join y (portion a d t) w' := by
    have g := of_join_single a'.1.1
    have eq : y.2 = .none := a'.2.elim And.left (fun i => (ho i.1).elim)
    refine ⟨⟨?_, flipTok _ _ a'.1.2 rfl⟩, .inl ⟨eq, rfl⟩⟩
    change Join _ (Heap.single a (flag (!c.held))) (w.1.1.set a (flag (!c.held)))
    rw [g.2.2.1, set_set]
    exact Heap.join_single g.2.1 _
  have i : w' ∈ ({q} ⋆ U ⋆ {u} ⋆ contents (.lock (!c.held)) c.fml) ⋆ {portion a d t} :=
    ⟨_, _, hy, rfl, nj⟩
  have perm : ({q} ⋆ U ⋆ {u} ⋆ contents (.lock (!c.held)) c.fml) ⋆ {portion a d t} =
      ({share a d t} ⋆ ({q} ⋆ U)) ⋆ ({u} ⋆ depositSet (.lock (!c.held)) a c.fml) := by
    rw [← united (partition ..), depositSet]
    change _ ⋆ ({marker (.lock (!c.held)) a} ⋆ _) = _
    ac_rfl
  rw [perm] at i
  obtain ⟨_, v', ⟨_, _, et, ⟨_, _, rfl, eU, k⟩, hl⟩, ⟨_, _, rfl, ip, hj⟩, hg⟩ := i
  refine ⟨w', rfl, known_union nj (known_part a' m) (known_portion (known_part (join_comm a') m) _ t),
    v', .add r ip hj ?_, _, _, ⟨_, _, et, ⟨_, _, iq, eU, k⟩, hl⟩, rfl, hg⟩
  exact flipTok _ (LCell.full c.held c.fml) f rfl

end SSA.HeapTest.Locks
