module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms

@[expose] public section

/-! Preservation of independent integer types in the elaborator store. Updating a root or joining
two classes preserves the prefix and every link within each operand. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps

/-- A later store respects links and already fixed types. Flexible roots may
be assigned independently, so checked arguments need not share a width. -/
structure Models (s q : Store) : Prop where
  links : ∀ i j, s.nodes[i]? = some (.link j) → q.get i = q.get j
  fixed : ∀ i u, s.nodes[i]? = some (.root (.valtype u)) → q.get i = .valtype u

variable {s q p : Store}

theorem root (hd : StoreDesc s) (i : Nat) (hi : i < s.nodes.size) :
    s.nodes[s.find i]? = some (.root (s.get i)) ∧ s.find i ≤ i := by
  obtain ⟨⟨v, hv⟩, hle⟩ := go_desc s hd i hi _ hi
  change s.nodes[s.find i]? = _ at hv
  exact ⟨by unfold Store.get; rw [hv], hle⟩

theorem models_self (hd : StoreDesc s) : Models s s := by
  constructor
  · intro i j h
    unfold Store.get; rw [find_link s hd i j h]
  · intro i u h
    unfold Store.get; rw [find_root s i _ h, h]

theorem Models.value (h : Models s q) (hd : StoreDesc s) (i : Nat) (hi : i < s.nodes.size) :
    q.get i = q.get (s.find i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hv := Array.getElem?_eq_getElem hi
    generalize s.nodes[i] = v at hv
    cases v with
    | root w => rw [find_root s i w hv]
    | link j =>
      have lt := hd i j hv
      rw [find_link s hd i j hv, h.links _ _ hv]
      exact ih j lt (Nat.lt_trans lt hi)

theorem Models.keep (h : Models s q) (hd : StoreDesc s) {i t}
    (hv : s.get i = .valtype t) : q.get i = .valtype t := by
  have hi := lt_size_of_get s i t hv
  rw [h.value hd i hi]
  exact h.fixed _ _ (by rw [← hv]; exact (root hd i hi).1)

theorem Models.back (h : Models p q) (e : Ext s p) : Models s q :=
  ⟨fun i j hi => h.links i j ((e.2 i (lt_of_getElem?_some hi)).trans hi),
    fun i u hi => h.fixed i u ((e.2 i (lt_of_getElem?_some hi)).trans hi)⟩

theorem trans (e : Ext s p) (f : Ext p q) : Ext s q :=
  ⟨e.1.trans f.1, fun i hi => (f.2 i (Nat.lt_of_lt_of_le hi e.1)).trans (e.2 i hi)⟩

theorem made (s : Store) (u : IValType) : Ext s (s.make (.valtype u)).2 := by
  simp [Ext, Store.make]
  intro i hi; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

theorem fresh_get (s : Store) (u : IValType) :
    (s.make (.valtype u)).2.get s.nodes.size = .valtype u := by
  have h : (s.make (.valtype u)).2.nodes[s.nodes.size]? = some (.root (.valtype u)) := by
    simp [Store.make]
  unfold Store.get; rw [find_root _ _ _ h, h]

/-- The output class is fresh even if it links several operand cells. -/
structure Region (s p : Store) (c : Nat) (t : IValType) : Prop where
  desc : StoreDesc p
  ext : Ext s p
  lt : c < p.nodes.size
  fresh : s.nodes.size ≤ p.find c
  typ : TorFlex t (p.get c)

theorem region_make (hd : StoreDesc s) (u) :
    Region s (s.make (.valtype u)).2 s.nodes.size u := by
  refine ⟨(inv_make s u hd).1, made s u, by simp [Store.make], ?_, .inl (fresh_get s u)⟩
  rw [find_root _ _ (.valtype u) (by simp [Store.make])]

private theorem update {a b t v} (ha : Region s p a t) (hb : Region s p b t)
    (hv : TorFlex t v) (ord : p.find a ≤ p.find b) (sz : q.nodes.size = p.nodes.size)
    (eq : ∀ i, q.nodes[i]? = if i = p.find a then some (.root v)
      else if i = p.find b then some (.link (p.find a)) else p.nodes[i]?) :
    Region s q a t ∧ q.get a = v ∧
      ∀ z, Models q z → z.get a = .valtype t → Models p z ∧ z.get b = .valtype t := by
  have ra := (root ha.desc a ha.lt).1
  have rb := (root hb.desc b hb.lt).1
  have hd : StoreDesc q := by
    intro i j h
    rw [eq] at h
    split at h
    · cases h
    · split at h
      · rename_i ne e; cases h; subst i; exact Nat.lt_of_le_of_ne ord (Ne.symm ne)
      · exact ha.desc i j h
  have ex : Ext s q := by
    refine ⟨by rw [sz]; exact ha.ext.1, fun i hi => ?_⟩
    rw [eq, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi ha.fresh)),
      ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hb.fresh))]
    exact ha.ext.2 i hi
  have qa : q.nodes[p.find a]? = some (.root v) := by simp [eq]
  have links {i j : Nat} (h : p.nodes[i]? = some (.link j)) : q.nodes[i]? = some (.link j) := by
    have na : i ≠ p.find a := fun e => by rw [e, ra] at h; cases h
    have nb : i ≠ p.find b := fun e => by rw [e, rb] at h; cases h
    simp [eq, na, nb, h]
  have walk (i : Nat) (hi : i < p.nodes.size) : q.find i = q.find (p.find i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hx := Array.getElem?_eq_getElem hi
      generalize p.nodes[i] = w at hx
      cases w with
      | root w => rw [find_root p i w hx]
      | link j =>
        have lt := ha.desc i j hx
        rw [find_link p ha.desc i j hx, find_link q hd i j (links hx)]
        exact ih j lt (Nat.lt_trans lt hi)
  have fa : q.find a = p.find a := (walk a ha.lt).trans (find_root q _ _ qa)
  have fb : q.find b = p.find a := by
    rw [walk b hb.lt]
    by_cases e : p.find b = p.find a
    · rw [e, find_root q _ _ qa]
    · rw [find_link q hd (p.find b) (p.find a) (by simp [eq, e]), find_root q _ _ qa]
  have ga : q.get a = v := by unfold Store.get; rw [fa, qa]
  refine ⟨⟨hd, ex, sz ▸ ha.lt, fa ▸ ha.fresh, ga ▸ hv⟩, ga, ?_⟩
  intro z hm hva
  have za : z.get (p.find a) = .valtype t := by rw [← fa, ← hm.value hd a (sz ▸ ha.lt), hva]
  have zb : z.get (p.find b) = .valtype t := by
    by_cases e : p.find b = p.find a
    · rw [e, za]
    · rw [hm.links (p.find b) (p.find a) (by simp [eq, e]), za]
  refine ⟨⟨fun i j h => hm.links i j (links h), fun i u h => ?_⟩, ?_⟩
  · by_cases ea : i = p.find a
    · rw [ea, ra] at h
      rcases ha.typ with ht | ht | ht <;> rw [ht] at h <;> cases h
      rw [ea, za]
    by_cases eb : i = p.find b
    · rw [eb, rb] at h
      rcases hb.typ with ht | ht | ht <;> rw [ht] at h <;> cases h
      rw [eb, zb]
    exact hm.fixed _ _ (by simp [eq, ea, eb, h])
  · rw [hm.value hd b (sz ▸ hb.lt), fb, za]

def settle (p : Store) (a : Nat) (t : IValType) : Store :=
  if p.get a = .valtype t then p else p.set a (.valtype t)

theorem Region.settle {a t} (h : Region s p a t) :
    let u := settle p a t
    Region s u a t ∧ u.get a = .valtype t ∧ ∀ z, Models u z → Models p z := by
  unfold NumericFrame.settle
  split
  · exact ⟨h, by assumption, fun _ m => m⟩
  have lt := Nat.lt_of_le_of_lt (root h.desc a h.lt).2 h.lt
  obtain ⟨hu, ht, hm⟩ := update (q := p.set a (.valtype t)) h h (.inl rfl) (le_refl _)
    (by simp [Store.set, lt]) (by
      intro i
      simp only [Store.set, lt, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases e : i = p.find a <;> simp [e, eq_comm])
  exact ⟨hu, ht, fun z m => (hm z m (m.keep hu.desc ht)).1⟩

theorem Region.next {a b t} (ha : Region s p a t) (hb : Region p q b t) :
    Region s q a t ∧ Region s q b t ∧ q.find a < q.find b := by
  have lt := Nat.lt_of_lt_of_le ha.lt hb.ext.1
  have agree := fun i (hi : i ≤ a) => (hb.ext.2 i (Nat.lt_of_le_of_lt hi ha.lt)).symm
  have f := find_eq_of_agree _ _ ha.desc a ha.lt lt agree
  have g := get_prefix _ _ ha.desc a ha.lt lt agree
  have ex := trans ha.ext hb.ext
  exact ⟨⟨hb.desc, ex, lt, f ▸ ha.fresh, g ▸ ha.typ⟩,
    ⟨hb.desc, ex, hb.lt, ha.ext.1.trans hb.fresh, hb.typ⟩,
    Nat.lt_of_le_of_lt (root hb.desc a lt).2 (Nat.lt_of_lt_of_le ha.lt hb.fresh)⟩

theorem Region.merge {a b t v} (ha : Region s p a t) (hb : Region s p b t)
    (hv : TorFlex t v) (ord : p.find a < p.find b) :
    Region s (p.merge a b v) a t ∧
      ∀ z, Models (p.merge a b v) z → z.get a = .valtype t → Models p z ∧ z.get b = .valtype t := by
  have hn := merge_nodes p a b v ha.desc ha.lt hb.lt (Nat.ne_of_lt ord)
  have lt := Nat.lt_of_le_of_lt (root hb.desc b hb.lt).2 hb.lt
  obtain ⟨hu, _, hm⟩ := update (q := p.merge a b v) ha hb hv (Nat.le_of_lt ord)
    (by simp [hn]) (by
      intro i
      rw [hn, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases e : p.find a = i
      · subst i; simp [Nat.lt_trans ord lt]
      · by_cases f : p.find b = i
        · subst i; simp [lt, e, Ne.symm e]
        · simp [e, Ne.symm e, f, Ne.symm f])
  exact ⟨hu, hm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
