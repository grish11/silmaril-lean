module

public import Silmaril.SSA.ExecGhost.Iteration.Defs

/-! # Sequencing and unguarded iteration for Neel Krishnaswami's *ssa-v2* -/

public section

namespace SSA.ExecGhost.Proofs

variable {𝔸 X : Type} {S : ActSig} {p : S.Kind → Kind}
  {R Q : Thread 𝔸 S X → Thread 𝔸 S X → Prop} {t u : Thread 𝔸 S X} {n : ℕ}

theorem stage_mono (h : Stage p R n t u) (f : ∀ c d, R c d → Q c d) :
    Stage p Q n t u := by
  induction h with
  | ready h =>
    cases h with
    | bot => exact .ready .bot
    | ret x => exact .ready (.ret x)
    | node a k l hp hr => exact .ready (.node a k l hp fun b => f _ _ (hr b))
  | observe k v g hp _ ih => exact .observe k v g hp ih
  | spin k v g hp hr => exact .spin k v g hp fun b => f _ _ (hr b)

theorem projects_stage (h : Projects p t u) : Stage p (Projects p) (delay p t u) t u := by
  obtain ⟨R, hr, step⟩ := h
  obtain ⟨n, hn⟩ := step _ _ hr
  have hx := stage_mono hn (Q := Projects p) (fun _ _ h => ⟨R, h, step⟩)
  exact Nat.sInf_mem (s := {i | Stage p (Projects p) i t u}) ⟨n, hx⟩

theorem stage_projects (h : Stage p (Projects p) n t u) : Projects p t u := by
  refine ⟨fun c d => Projects p c d ∨ ∃ i, Stage p (Projects p) i c d, .inr ⟨n, h⟩, ?_⟩
  rintro c d (h | ⟨i, h⟩)
  · exact ⟨_, stage_mono (projects_stage h) fun _ _ => Or.inl⟩
  · exact ⟨i, stage_mono h fun _ _ => Or.inl⟩

theorem projects_cases (h : Projects p t u) :
    Head p (Projects p) t u ∨
    ∃ (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X),
      t = Tree.node ⟨.inl k, v⟩ f ∧ p k = .observe ∧
      ∀ b, Projects p (f b) u ∧ (delay p (f b) u < delay p t u ∨ u = ⊥) := by
  generalize he : delay p t u = n
  have hl : Stage p (Projects p) n t u := he ▸ projects_stage h
  cases hl with
  | ready hh => exact Or.inl hh
  | observe k v f hp hs =>
    exact Or.inr ⟨k, v, f, rfl, hp, fun b =>
      ⟨stage_projects (hs b), Or.inl (Nat.lt_succ_of_le (Nat.sInf_le (hs b)))⟩⟩
  | spin k v f hp hs => exact Or.inr ⟨k, v, f, rfl, hp, fun b => ⟨hs b, Or.inr rfl⟩⟩

theorem projects_of_erases (h : Erases p t u) : Projects p t u := by
  have go : ∀ n (t u : Thread 𝔸 S X), Layer p (Erases p) n t u → Stage p (Erases p) n t u := by
    intro n t u h
    induction h with
    | ready h => exact .ready h
    | observe k v f hp _ ih => exact .observe k v f hp ih
  exact ⟨Erases p, h, fun _ _ hh => ⟨_, go _ _ _ (erases_layer hh)⟩⟩

private theorem stage_pad (h : Stage p R n t u) (m : ℕ) : Stage p R (n + m) t u := by
  induction h with
  | ready h => exact .ready h
  | spin k v f hp hr => exact .spin k v f hp hr
  | observe k v f hp _ ih =>
    rw [Nat.add_right_comm]
    exact .observe k v f hp ih

private theorem matching_ret {x : X} (h : Projects p (Tree.ret x) u) : u = Tree.ret x := by
  rcases projects_cases h with hh | ⟨_, _, _, e, _⟩
  · exact head_ret hh
  · exact (Tree.ret_ne_node _ _ _ e).elim

variable {Y : Type} {f g : X → Thread 𝔸 S Y}

/-- At most one return of the erased head can contribute a second prefix. -/
private theorem bind_stage {P : Thread 𝔸 S Y → Thread 𝔸 S Y → Prop}
    (next : ∀ t u, Projects p t u → P (Tree.bind t f) (Tree.bind u g))
    (h : Projects p t u)
    (finish : ∀ x, u = Tree.ret x → ∃ m, Stage p P m (f x) (g x)) :
    ∃ m, Stage p P m (Tree.bind t f) (Tree.bind u g) := by
  have common : ∃ m, ∀ x, u = Tree.ret x → Stage p P m (f x) (g x) := by
    by_cases hr : ∃ x, u = Tree.ret x
    · obtain ⟨x, hx⟩ := hr
      obtain ⟨m, hm⟩ := finish _ hx
      exact ⟨m, fun y hy => Tree.ret_inj (hx.symm.trans hy) ▸ hm⟩
    · exact ⟨0, fun x hx => (hr ⟨x, hx⟩).elim⟩
  obtain ⟨m, hm⟩ := common
  have go : ∀ n t u, Stage p (Projects p) n t u →
      (∀ x, u = Tree.ret x → Stage p P m (f x) (g x)) →
      Stage p P (m + n) (Tree.bind t f) (Tree.bind u g) := by
    intro n t u hs
    induction hs with
    | ready hh =>
      intro hf
      cases hh with
      | ret x => rw [Tree.ret_bind, Tree.ret_bind]; exact stage_pad (hf x rfl) _
      | bot => rw [Tree.bot_bind, Tree.bot_bind]; exact .ready .bot
      | node a k l hp hk =>
        rw [Tree.bind_node, Tree.bind_node]
        exact .ready (.node a _ _ hp fun b => next _ _ (hk b))
    | observe k v l hp _ ih =>
      intro hf
      rw [Tree.bind_node, ← Nat.add_assoc]
      exact .observe k v _ hp fun b => ih b hf
    | spin k v l hp hl =>
      intro _
      rw [Tree.bind_node, Tree.bot_bind]
      exact .spin k v _ hp fun b => by simpa only [Tree.bot_bind] using next _ _ (hl b)
  exact ⟨_, go _ _ _ (projects_stage h) hm⟩

theorem projects_bind (h : Projects p t u) (hk : ∀ x, Projects p (f x) (g x)) :
    Projects p (Tree.bind t f) (Tree.bind u g) := by
  let P (a b : Thread 𝔸 S Y) := Projects p a b ∨
    ∃ t u, Projects p t u ∧ a = Tree.bind t f ∧ b = Tree.bind u g
  have next : ∀ t u, Projects p t u → P (Tree.bind t f) (Tree.bind u g) :=
    fun t u h => .inr ⟨t, u, h, rfl, rfl⟩
  have lift : ∀ a b, Projects p a b → ∃ n, Stage p P n a b :=
    fun _ _ h => ⟨_, stage_mono (projects_stage h) fun _ _ => Or.inl⟩
  refine ⟨P, next _ _ h, ?_⟩
  rintro _ _ (h | ⟨_, _, h, rfl, rfl⟩)
  · exact lift _ _ h
  · exact bind_stage next h fun x _ => lift _ _ (hk x)

end SSA.ExecGhost.Proofs
