module

public import Silmaril.SSA.MergeRuns.Atomic.Defs

/-!
# Complete observations of a pair of actions

Silmaril proofs for Neel Krishnaswami's *ssa-v2*, §§7.5–7.6. We use his
`AShow.of_op_bind` decomposition, which includes infinite waiting, and
`Env.Idle.part` to transfer such waits. See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W} {c d e : Tree S.R X} {h i k : W} {q r : E.Q}
  {D B N : Finset 𝔸} {hs : List W} {qs : List E.Q} {ms : List (Finset 𝔸 × Bool)}
  {J : Tree S.R X → W → Prop}

theorem atom_next {x : Tree S.R X} {g w v : W} (a : Atom M c h e k)
    (hj : Join h g w) (hs : M.Step c w B x v) :
    B = ∅ ∧ x = e ∧ Join k g v := by
  obtain ⟨f, κ, rfl, hnext⟩ := a.action
  obtain ⟨_, rfl, st⟩ := hs.of_op_bind
  exact (hnext hj).2 st

theorem atom_persInv (a : Atom M c h e k) (hj : M.PersInv J) (he : J e k) :
    M.PersInv (fun d i => (d = c ∧ i = h) ∨ J d i) := by
  constructor
  · rintro _ _ _ _ _ _ _ (⟨rfl, rfl⟩ | hi) j st
    · obtain ⟨_, rfl, j'⟩ := atom_next a j st
      exact ⟨_, j', .inr he⟩
    · obtain ⟨_, j', hi'⟩ := hj.frame hi j st
      exact ⟨_, j', .inr hi'⟩
  · rintro _ _ _ _ _ _ _ _ _ _ _ (⟨rfl, rfl⟩ | hi) j st j' g g' fresh
    · obtain ⟨rfl, rfl, jk⟩ := atom_next a j st
      obtain rfl := join_cancel j' jk
      exact a.mobile g g' fresh
    · exact hj.move hi j st j' g g' fresh
  · rintro _ _ _ _ _ _ (⟨rfl, rfl⟩ | hi) j node
    · obtain ⟨_, _, eq, hnext⟩ := a.action
      rw [eq, Tree.op, Tree.bind_node] at node
      obtain rfl := Tree.node_act_inj node
      exact (hnext j).1
    · exact hj.safe hi j node

/-- Use the same scheduling argument for the four original observations and a
reachable fault at a particular environment state. -/
private abbrev Test (E : Env 𝔸 W) (X : Type u) := AOb 𝔸 W E.Q X ⊕ E.Q

private def observes (M : Machine 𝔸 S W) (E : Env 𝔸 W) (D : Finset 𝔸)
    (c : Tree S.R X) (h : W) (q : E.Q) : Test E X → Prop :=
  Sum.elim (M.AShow E D c h q) (FaultAt M E D c h q)

private def idle (E : Env 𝔸 W) (h : W) (D : Finset 𝔸) (q : E.Q) : Test E X → Prop :=
  Sum.elim (E.Idle h D q) (fun _ => False)

private def before (N : Finset 𝔸) (t : Test E X) : Test E X :=
  Sum.map (AOb.pre ∅ N) id t

variable {z : AOb 𝔸 W E.Q X ⊕ E.Q}

private theorem observe_idle (hz : idle E h D q z) : observes M E D c h q z := by
  cases z with
  | inl ob => exact Env.Idle.show c hz
  | inr _ => exact False.elim hz

omit [Nominal 𝔸 X] in
private theorem idle_part (le : room h ⊆ room k) (hs : supp k ⊆ D)
    (hz : idle E h D q z) : idle E k D q z := by
  cases z with
  | inl ob => exact Env.Idle.part (fun _ hf => le hf) (hs.trans Finset.subset_union_left) hz
  | inr _ => exact hz

private theorem observe_moves (mv : E.Moves h D q N r) (hz : observes M E (D ∪ N) c h r z) :
    observes M E D c h q (before N z) := by
  cases z with
  | inl ob => exact mv.show hz
  | inr _ =>
    apply FaultAt.of_runs (mv.runs c)
    rwa [Finset.union_empty]

private theorem observe_step (a : Atom M c h e k) (hf : E.Fits h q) (hf' : E.Fits k q)
    (hz : observes M E D e k q z) : observes M E D c h q z := by
  obtain ⟨_, hj⟩ := hf
  obtain ⟨_, hj'⟩ := hf'
  have st := a.mobile hj hj' (Finset.disjoint_empty_left _)
  have run : M.ARuns E D c h q ∅ ∅ e k q := by
    simpa only [Finset.union_empty] using
      ARuns.step hj st hj' (Finset.disjoint_empty_left D) (ARuns.refl _ _ _ _)
  cases z with
  | inl ob =>
    have hs : M.AShow E (D ∪ ∅ ∪ ∅) e k q ob := by rwa [Finset.union_empty, Finset.union_empty]
    change M.AShow E D c h q ob
    simpa only [AOb.pre_empty] using run.show hs
  | inr _ =>
    apply FaultAt.of_runs run
    rwa [Finset.union_empty, Finset.union_empty]

/-- Either the action never steps (including infinite marked moves), or split
at the first step. A pending atom cannot itself be the faulting node. -/
private theorem observe_cases (a : Atom M c h e k) (hz : observes M E D c h q z) :
    idle E h D q z ∨ ∃ N r z', E.Moves h D q N r ∧ E.Fits k r ∧
      observes M E (D ∪ N) e k r z' ∧ z = before N z' := by
  obtain ⟨act, κ, rfl, next⟩ := a.action
  cases z with
  | inl ob =>
    rcases AShow.of_op_bind hz with hz | ⟨N, r, _, _, _, _, _, ob', mv, j, st, j', _, ht, eq⟩
    · exact .inl hz
    obtain ⟨rfl, he, jk⟩ := (next j).2 st
    rw [join_cancel j' jk, he, Finset.union_empty] at ht
    exact .inr ⟨N, r, .inl ob', mv, ⟨_, jk⟩, ht, congrArg Sum.inl eq⟩
  | inr p =>
    obtain ⟨_, _, _, _, w, b, f, run, jw, node, fault⟩ := hz
    rcases run.of_op_bind rfl with ⟨eq, rfl, _, _⟩ |
      ⟨N, r, _, _, _, _, _, _, _, mv, j, st, j', _, rest, _⟩
    · rw [eq, Tree.op, Tree.bind_node] at node
      obtain rfl := Tree.node_act_inj node
      exact ((next jw).1 fault).elim
    obtain ⟨rfl, he, jk⟩ := (next j).2 st
    rw [join_cancel j' jk, he, Finset.union_empty] at rest
    exact .inr ⟨N, r, .inr p, mv, ⟨_, jk⟩, ⟨_, _, _, _, w, b, f, rest, jw, node, fault⟩, rfl⟩

variable {x : Tree S.R X}

/-- A wait at the middle part can be moved before or after the shortcut.
This covers a wait that never ends as well as one followed by the second step. -/
private theorem drop_test (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (hf : E.Fits h q) (hz : observes M E D c h q z) : observes M E D d h q z := by
  rcases observe_cases a hz with wait | ⟨N, r, z', mv, hi, obs, rfl⟩
  · exact observe_idle wait
  apply observe_moves mv
  have hh' : supp h ⊆ D ∪ N := hh.trans Finset.subset_union_left
  have hk' : supp k ⊆ D ∪ N := hk.trans Finset.subset_union_left
  rcases le with left | right
  · rcases observe_cases b obs with wait | ⟨N', p, z'', mv', hf', rest, rfl⟩
    · exact observe_idle (idle_part left hh' wait)
    have early := mv'.part (fun _ hfit => left hfit) (mv'.disjoint.mono_right hh')
    exact observe_moves early (observe_step s (left (mv'.fits hi)) hf' rest)
  · apply observe_step s (mv.fits hf) (right hi)
    rcases observe_cases b obs with wait | ⟨N', p, z'', mv', _, rest, rfl⟩
    · exact observe_idle (idle_part right hk' wait)
    have late := mv'.part (fun _ hfit => right hfit) (mv'.disjoint.mono_right hk')
    exact observe_moves late rest

private theorem insert_test (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (ge : room h ∩ room k ⊆ room i) (hf : E.Fits h q)
    (hz : observes M E D d h q z) : observes M E D c h q z := by
  rcases observe_cases s hz with wait | ⟨N, r, z', mv, hk, rest, rfl⟩
  · exact observe_idle wait
  have hh := mv.fits hf
  have hi : E.Fits i r := ge ⟨hh, hk⟩
  exact observe_moves mv (observe_step a hh hi (observe_step b hi hk rest))

theorem atom_drop (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (hf : E.Fits h q) :
    (∀ ob, M.AShow E D c h q ob → M.AShow E D d h q ob) ∧
      (∀ r, FaultAt M E D c h q r → FaultAt M E D d h q r) := by
  exact ⟨fun ob => drop_test (z := .inl ob) a b s le hh hk hf,
    fun r => drop_test (z := .inr r) a b s le hh hk hf⟩

theorem atom_insert (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (ge : room h ∩ room k ⊆ room i) (hf : E.Fits h q) :
    (∀ ob, M.AShow E D d h q ob → M.AShow E D c h q ob) ∧
      (∀ r, FaultAt M E D d h q r → FaultAt M E D c h q r) := by
  exact ⟨fun ob => insert_test (z := .inl ob) a b s ge hf,
    fun r => insert_test (z := .inr r) a b s ge hf⟩

theorem atom_agreeNom (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (ge : room h ∩ room k ⊆ room i)
    (hh : supp h ⊆ D) (hk : supp k ⊆ D) : M.AgreeNom D c d h := by
  apply agreeNom_iff.mpr
  constructor
  · refine refNom_of_show (fun E _ D' q hs _ _ hf ob ho => ?_)
    exact ⟨ob, (atom_drop a b s le (hh.trans hs) (hk.trans hs) hf).1 ob ho, rfl⟩
  · refine refNom_of_show (fun E _ D' q _ _ _ hf ob ho => ?_)
    exact ⟨ob, (atom_insert a b s ge hf).1 ob ho, rfl⟩

end SSA.MergeRuns.Proofs
