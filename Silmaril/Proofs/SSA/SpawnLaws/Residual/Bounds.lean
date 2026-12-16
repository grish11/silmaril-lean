module

public import Silmaril.SSA.SpawnLaws.Residual.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Machine

universe u

variable {S : ActSig.{u}} {X Y Z : Type u} {c : Tree S.R X} {A : S.Act → Prop}
  {P : X → Prop} {Q : Y → Prop}

theorem bounds_ret {x : X} (px : P x) : Bounds A P (Tree.ret x) :=
  ⟨(· = Tree.ret x), rfl, fun _ e => Tree.ret_inj e ▸ px,
    fun a κ e => (Tree.ret_ne_node x a κ e.symm).elim⟩

theorem bounds_leaf {x : X} (b : Bounds A P (Tree.ret x)) : P x := by
  obtain ⟨_, h, leaf, _⟩ := b
  exact leaf _ h

theorem bounds_node {a : S.Act} {κ : S.R a → Tree S.R X} (b : Bounds A P (_root_.SSA.Tree.node a κ)) :
    A a ∧ ∀ r, Bounds A P (κ r) := by
  obtain ⟨J, h, leaf, node⟩ := b
  exact ⟨(node _ _ h).1, fun r => ⟨J, (node _ _ h).2 r, leaf, node⟩⟩

theorem bounds_acts (b : Bounds A P c) : Acts A c :=
  ⟨Bounds A P, b, fun _ _ _ h e => bounds_node (e ▸ h)⟩

theorem bounds_of_acts (b : Acts A c) : Bounds A (fun _ => True) c :=
  ⟨Acts A, b, fun _ _ => trivial, fun _ _ h => h.node⟩

theorem bounds_bind {k : X → Tree S.R Y} (b : Bounds A P c)
    (hk : ∀ x, P x → Bounds A Q (k x)) : Bounds A Q (c.bind k) := by
  let J := fun e => Bounds A Q e ∨ ∃ d, Bounds A P d ∧ d.bind k = e
  refine ⟨J, .inr ⟨_, b, rfl⟩, ?_, ?_⟩
  · rintro y (h | ⟨d, hd, eq⟩)
    · exact bounds_leaf h
    rcases Tree.cases d with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at eq
      exact (Tree.bot_ne_ret y eq).elim
    · rw [Tree.ret_bind] at eq
      exact bounds_leaf (eq ▸ hk x (bounds_leaf hd))
    · rw [Tree.bind_node] at eq
      exact (Tree.ret_ne_node _ _ _ eq.symm).elim
  · rintro a κ (h | ⟨d, hd, eq⟩)
    · exact ⟨(bounds_node h).1, fun r => .inl ((bounds_node h).2 r)⟩
    rcases Tree.cases d with rfl | ⟨x, rfl⟩ | ⟨a', κ', rfl⟩
    · rw [Tree.bot_bind] at eq
      exact (Tree.bot_ne_node a κ eq).elim
    · rw [Tree.ret_bind] at eq
      have h := bounds_node (eq ▸ hk x (bounds_leaf hd))
      exact ⟨h.1, fun r => .inl (h.2 r)⟩
    · rw [Tree.bind_node] at eq
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact ⟨(bounds_node hd).1, fun r => .inr ⟨κ' r, (bounds_node hd).2 r, rfl⟩⟩

theorem bounds_prefix {k : X → Tree S.R Y} (h : Acts A (c.bind k)) :
    Bounds A (fun x => Acts A (k x)) c := by
  refine ⟨fun t => Acts A (t.bind k), h, fun x hx => ?_, fun a κ hn => ?_⟩
  · simpa only [Tree.ret_bind] using hx
  · change Acts A ((_root_.SSA.Tree.node a κ).bind k) at hn
    rw [Tree.bind_node] at hn
    exact hn.node

theorem bounds_mono {P' : X → Prop} (b : Bounds A P c) (h : ∀ x, P x → P' x) : Bounds A P' c :=
  ⟨Bounds A P, b, fun x hx => h x (bounds_leaf hx), fun _ _ hn => bounds_node hn⟩

-- Use the finite silent prefix of the first observable loop head.
theorem bounds_dagger {d : X → Tree S.R (Y ⊕ X)}
    (hd : ∀ x, P x → Bounds A (Sum.elim Q P) (d x)) {x : X} (hx : P x) :
    Bounds A Q (Tree.dagger d x) := by
  have silent : ∀ {x y}, Tree.Silent d x y → P x → P y := by
    intro x y path
    induction path with
    | refl => exact id
    | step eq _ ih =>
      intro h
      have b := hd _ h
      rw [eq] at b
      exact ih (bounds_leaf (P := Sum.elim Q P) b)
  let k := Sum.elim Tree.ret (Tree.dagger d)
  let J := fun t => ∃ b, Bounds A (Sum.elim Q P) b ∧ t = b.bind k
  have norm : ∀ t, J t → t ≠ ⊥ →
      ∃ b, Bounds A (Sum.elim Q P) b ∧ t = b.bind k ∧ ∀ x, b ≠ Tree.ret (.inr x) := by
    rintro t ⟨b, hb, rfl⟩ nt
    by_cases h : ∃ i, b = Tree.ret (.inr i)
    · obtain ⟨i, rfl⟩ := h
      rw [Tree.ret_bind] at nt ⊢
      obtain ⟨j, path, n, e⟩ := Tree.dagger_ne_bot (c := d) (x := i) nt
      exact ⟨d j, hd j (silent path (bounds_leaf (P := Sum.elim Q P) hb)), e.trans (Tree.dagger_fix _ _), n⟩
    · exact ⟨b, hb, rfl, fun i eq => h ⟨i, eq⟩⟩
  refine ⟨J, ⟨_, hd _ hx, Tree.dagger_fix _ _⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, hb, eq, n⟩ := norm _ hy (Tree.bot_ne_ret y).symm
    rcases Tree.cases b with rfl | ⟨v, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at eq
      exact (Tree.bot_ne_ret _ eq.symm).elim
    · cases v with
      | inr i => exact (n i rfl).elim
      | inl z =>
        rw [Tree.ret_bind] at eq
        obtain rfl := Tree.ret_inj eq
        exact bounds_leaf (P := Sum.elim Q P) hb
    · rw [Tree.bind_node] at eq
      exact (Tree.ret_ne_node _ _ _ eq).elim
  · intro a κ ha
    obtain ⟨b, hb, eq, n⟩ := norm _ ha (Tree.bot_ne_node a κ).symm
    rcases Tree.cases b with rfl | ⟨v, rfl⟩ | ⟨a', κ', rfl⟩
    · rw [Tree.bot_bind] at eq
      exact (Tree.bot_ne_node _ _ eq.symm).elim
    · cases v with
      | inr i => exact (n i rfl).elim
      | inl z =>
        rw [Tree.ret_bind] at eq
        exact (Tree.ret_ne_node z a κ eq.symm).elim
    · rw [Tree.bind_node] at eq
      obtain rfl := Tree.node_act_inj eq
      obtain rfl := Tree.node_inj eq
      exact ⟨(bounds_node hb).1, fun r => ⟨_, (bounds_node hb).2 r, rfl⟩⟩

end Silmaril.SSA.SpawnLaws.Proofs
