module

public import Silmaril.SSA.RAMovingFrame.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms

/-! Reverse the temporary-view comparison in RAMovingFrame. The argument
adapts Neel Krishnaswami's `Returns.show` to unrestricted environments.
See *ssa-v2*, concurrent (A3), and `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Unrestricted.Proofs
open Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ y : A} {h k g w w' : WStore A V} {U : View A} {B : Finset A} {z : X}

private theorem fork_part (key : h.val.val τ = some (.view U)) (j : Join h g w)
    (st : (raW A V).Step (Tree.op ⟨RKind.fork, τ⟩) w B (Tree.ret y) w')
    (j' : Join k g w') :
    B = {y} ∧ y ∉ supp h ∧ k.1 = h.1.put y (some (.view U)) ∧ ∃ p, Join h p k := by
  obtain ⟨_, b, eq, mem, sub, _, apart, ret⟩ := step_op_iff.mp st.of_sub
  have hy := Tree.ret_inj ret
  subst b
  obtain ⟨cell, _, ec, hf, name, fresh, _, upd⟩ := newStep_mem
    (fun _ _ _ e fix _ => forkF_fix e fix) eq mem sub apart (Finset.disjoint_empty_right _)
  change Join h.1 g.1 w.1 at j
  change Join k.1 g.1 w'.1 at j'
  rw [Store.join_val j key] at ec
  obtain rfl := Option.some.inj ec
  obtain rfl := Option.some.inj hf
  have fg : y ∉ supp g.1 := fun e => fresh (Store.supp_le_left (join_comm j) e)
  have fh : y ∉ supp h.1 := fun e => fresh (Store.supp_le_left j e)
  have missing : h.1.val y = none := Store.val_eq_none fh
  have jk : Join (h.1.put y (some (.view U))) g.1 w'.1 := by
    rw [upd]
    exact Store.join_put j (Store.val_eq_none fg) _
  have copy := join_cancel j' jk
  have add : Join (Store.empty.put y (some (.view U))) h.1 k.1 := by
    rw [copy]
    exact Store.join_put (join_comm (join_emp h.1)) missing _
  exact ⟨name, by rwa [StInv.supp_val], copy, ⟨_, k.wf.down add⟩, join_comm add⟩

private theorem join_part (key : h.val.val τ = some (.view U)) (fresh : y ∉ supp h)
    (copy : k.1 = h.1.put y (some (.view U))) {r : WStore A V} {u : Unit} (j : Join k g w)
    (st : (raW A V).Step (Tree.op ⟨RKind.join, (τ, y)⟩) w B (Tree.ret u) w')
    (j' : Join r g w') : B = ∅ ∧ r = h := by
  obtain ⟨_, _, eq, mem, sub, _, _, _⟩ := step_op_iff.mp st.of_sub
  obtain ⟨empty, ne, _, _, _, _, ea, eb, ⟨L, T, rfl, rfl, rfl, rfl⟩, upd⟩ :=
    relStep_mem eq mem sub
  change Join k.1 g.1 w.1 at j
  change Join r.1 g.1 w'.1 at j'
  have a : k.1.val τ = some (.view U) := by rw [copy, Store.put_val_ne _ _ ne, key]
  have b : k.1.val y = some (.view U) := by rw [copy, Store.put_val_self]
  rw [Store.join_val j a] at ea
  rw [Store.join_val j b] at eb
  cases ea
  cases eb
  have same : U ⊔ U = U := View.ext_ts (funext fun _ => max_self _)
  rw [StInv.supp_val] at fresh
  have drop : (k.1.put y none).put τ (some (.view U)) = h.1 := by
    apply Store.ext_val
    funext t
    by_cases e : t = τ
    · subst t; rw [Store.put_val_self, key]
    by_cases f : t = y
    · subst t; rw [Store.put_val_ne _ _ e, Store.put_val_self, Store.val_eq_none fresh]
    simp [copy, Store.put_val, e, f]
  have jk : Join h.1 g.1 w'.1 := by
    rw [upd, same, ← drop]
    exact Store.join_put (Store.join_put j (Store.join_none j (b ▸ Option.some_ne_none _)) none)
      (Store.join_none j (a ▸ Option.some_ne_none _)) _
  exact ⟨empty, Subtype.ext (join_cancel j' jk)⟩

/-- The copy preserves every name of the original part. An environment may
wait indefinitely beside it, but cannot claim any of those names. -/
private theorem project {E : Env A (WStore A V)} {D : Finset A} {q : E.Q}
    {ob : AOb A (WStore A V) E.Q X} (key : h.val.val τ = some (.view U))
    (hs : (raW A V).AShow E D (temporary τ (Tree.ret z)) h q ob) :
    (∃ B N r, ob = .exit B N z h r ∧ E.Moves h D q N r ∧ Disjoint B (supp h)) ∨
      E.Idle h D q ob := by
  rw [temporary, Tree.node_eq_bind] at hs
  rcases AShow.of_op_bind hs with idle | ⟨N, r, _, _, B, y, k, _, m, j, st, j', _, more, rfl⟩
  · exact .inr idle
  obtain ⟨be, fresh, copy, p, add⟩ := fork_part key j st j'
  have room : ∀ g, (∃ w, Join k g w) → ∃ w, Join h g w := by
    rintro g ⟨w, jw⟩
    obtain ⟨u, hu, _⟩ := join_assoc (join_comm add) jw
    exact ⟨u, hu⟩
  have names : supp (𝔸 := A) h ⊆ supp k := by
    rw [WStore.w1 _ _ _ add]
    exact Finset.subset_union_left
  rw [joinThen, Tree.node_eq_bind] at more
  rcases AShow.of_op_bind more with idle | ⟨L, t, _, _, C, u, h', _, n, f, st', f', _, last, rfl⟩
  · rw [idle.pre]
    exact .inr (m.idle ((idle.part room (names.trans Finset.subset_union_right)).anti
      Finset.subset_union_left))
  obtain ⟨e, same⟩ := join_part key fresh copy f st' f'
  subst C
  subst h'
  have n' := n.part room (n.disjoint_part.mono_right names)
  rcases AShow.of_ret last with ⟨J, r', rfl, stop⟩ | idle
  · left
    refine ⟨B ∪ (∅ ∪ ∅), N ∪ (L ∪ J), r', rfl,
      m.trans ((n'.trans (stop.anti Finset.subset_union_left)).anti Finset.subset_union_left), ?_⟩
    simpa only [be, Finset.union_empty, Finset.disjoint_singleton_left] using fresh
  · rw [idle.pre, idle.pre]
    exact .inr (m.idle ((n'.idle (idle.anti Finset.subset_union_left)).anti Finset.subset_union_left))

theorem temporary_agree (key : h.val.val τ = some (.view U)) (hz : supp (𝔸 := A) z ⊆ supp h) :
    (raW A V).AgreeAlong (Tree.ret z) (temporary τ (Tree.ret z)) h := by
  refine agreeAlong_iff.mpr ⟨temporary_along key z, ?_⟩
  constructor
  · rintro E D q _ N r _ ⟨B, u, k, ex, rfl⟩
    rcases project (ob := .exit B N u k r) key ex with ⟨_, _, _, eq, moves, bd⟩ | idle
    · cases eq
      exact ⟨∅, z, h, moves.ret _, Res.mk_eq_empty
        (by rw [supp_prod]; exact bd.mono_right (Finset.union_subset hz subset_rfl))⟩
    · cases idle
  · intro E D q _ r hs
    rcases project (ob := .cover r) key hs with ⟨_, _, _, eq, _⟩ | idle
    · cases eq
    · exact idle.show _
  · intro E D q _ r hs
    rcases project (ob := .div r) key hs with ⟨_, _, _, eq, _⟩ | idle
    · cases eq
    · exact idle.show _
  · intro E D q _ hs
    rcases project (ob := .inf) key hs with ⟨_, _, _, eq, _⟩ | idle
    · cases eq
    · exact idle.show _

end SSA.SeparationComparison.Unrestricted.Proofs
