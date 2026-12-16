module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

open Silmaril.SSA.RAMovingFrame

variable {τ ρ x y : A} {v : Val A} {w k : WStore A (Val A)} {B : Finset A}

variable {H : Hist A (Val A)} {P U : View A} {t : ℕ}

abbrev load (τ x : A) : (raSig A (Val A)).Act := ⟨.read, (τ, x)⟩

omit [DecidableEq A] [Infinite A] in
theorem lower_read (τ x : A) : lower τ (read x) = Tree.op (load τ x) := Tree.mapSig_op _ _ _

omit [Infinite A] in
private theorem restore (hist : w.val.val x = some (.hist H)) :
    w.val.put x (some (.hist H)) = w.val :=
  Store.ext_val (funext fun a => by by_cases e : a = x <;> simp [Store.put_val, e, hist])

theorem select_msg (key : w.val.val τ = some (.view U)) (hist : w.val.val x = some (.hist H))
    (lt : U.ts x ≤ t) (m : H.msg t = some (v, P))
    {f : Val A → Tree (raSig A (Val A)).R X} (fs : Tree.FinSupp A (Tree.node (load τ x) f)) :
    ∃ k : WStore A (Val A), (raW A (Val A)).Step (Tree.node (load τ x) f) w ∅ (f v) k ∧
      k.val = w.val.put τ (some (.view (U ⊔ P))) := by
  have ne : τ ≠ x := by rintro rfl; rw [key] at hist; cases hist
  let r := w.val.put τ (some (.view (U ⊔ P)))
  have out : Out τ x (readF x) w.val v r :=
    ⟨ne, _, _, _, _, key, hist, ⟨U, H, t, P, rfl, rfl, lt, m, rfl, rfl⟩, by rw [restore hist]⟩
  have st : (raMachine A (Val A)).Step (Tree.node (load τ x) f) w.val ∅ (f v) r :=
    Step.node_fin fs (relStep_some ⟨v, _, out⟩) ⟨v, _, out, rfl⟩
  obtain ⟨k, eq, step⟩ := st.sub ra_keeps
  exact ⟨k, step, eq⟩

theorem load_inv (key : w.val.val τ = some (.view U)) (hist : w.val.val x = some (.hist H))
    {f : Val A → Tree (raSig A (Val A)).R X} {d : Tree (raSig A (Val A)).R X}
    (st : (raW A (Val A)).Step (Tree.node (load τ x) f) w B d k) :
    ∃ t b P, U.ts x ≤ t ∧ H.msg t = some (b, P) ∧ d = f b ∧
      k.val = w.val.put τ (some (.view (U ⊔ P))) := by
  obtain ⟨_, b, hs, hm, sub, _, _, next⟩ := (Step.of_sub st).node_inv
  obtain ⟨_, _, _, _, _, _, ku, kh, ⟨_, _, t, P, rfl, rfl, lt, m, rfl, rfl⟩, eq⟩ :=
    relStep_mem hs hm sub
  cases key.symm.trans ku
  cases hist.symm.trans kh
  rw [restore hist] at eq
  exact ⟨t, b, P, lt, m, next, eq⟩

theorem load_support (τ x : A) : Tree.FinSupp A (Tree.op (load τ x)) :=
  ⟨supp (load τ x), Tree.supports_op (supp_supports _)⟩

omit [DecidableEq A] [Infinite A] in
theorem single_last (v : Val A) (P : View A) : (Hist.empty.add 0 (v, P)).Last 0 := by
  refine ⟨by simp, fun s present => ?_⟩
  by_contra pos
  exact present (Hist.add_msg_ne _ _ (show s ≠ 0 by omega))

theorem changes (pos : 0 < t) (key : w.val.val τ = some (.view View.zero))
    (hist : w.val.val x = some (.hist (Hist.empty.add 0 (v, View.zero.set y t)))) :
    (raW A (Val A)).out (lower τ (read x)) w ≠ (raW A (Val A)).out (Tree.ret v) w := by
  rw [lower_read]
  intro eq
  obtain ⟨k, st, upd⟩ := select_msg key hist (t := 0) le_rfl (Hist.add_msg_self ..) (load_support τ x)
  have e := Exits.step_empty st (.ret ..)
  have inc := ((out_eq_iff_refAt.mp eq).1.resolve_left (raW A (Val A)).not_faults_ret).2.1
  obtain ⟨_, _, _, r, same⟩ := inc _ ⟨_, _, _, e, rfl⟩
  obtain ⟨_, _, rfl⟩ := (raW A (Val A)).exits_ret_iff.mp r
  rw [(Prod.mk.inj (Res.mk_empty_eq same)).2.symm] at upd
  have a := congrArg (fun z : Store A (Val A) => z.val τ) upd
  rw [key, Store.put_val_self] at a
  have bad := congrArg (fun V : View A => V.ts y) (Cell.view.inj (Option.some.inj a))
  change 0 = max 0 ((View.zero.set y t).ts y) at bad
  simp at bad
  omega

end SSA.SeparationComparison.Reachable.Proofs
