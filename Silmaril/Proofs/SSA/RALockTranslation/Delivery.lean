module

public import Silmaril.SSA.RALockTranslation.Delivery.Defs

/-! Release and reacquisition using reserved views in Neel
Krishnaswami's named lock machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {τ ρ x : A} {U T V : View A} {F : Finset L} {B C : Finset A}
  {w : WStore A (Val A)} {y z : WStore A (Val A) × Free L}
  {H : Hist A (Val A)} {v : Val A}

/-- The temporary binders may be chosen distinct and fresh for D.
This constructs two actual exits without a scheduling assumption. -/
theorem delivery_exists (hr : ρ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hv : w.val.val ρ = some (.view V)) (D : Finset A) :
    ∃ n m z, n ≠ m ∧ Disjoint {n, m} D ∧ Delivery g i τ ρ w F {n} {m} z := by
  obtain ⟨n, ⟨p, G⟩, hd, give⟩ := return_exists (F := F) hu ht D
  obtain ⟨_, rfl, _, _, _, _, _, _, step⟩ := return_exit give
  have eq := (copyJoin_store hu ht step).2
  have he : p.val.val (g.key i) = some (.view (T ⊔ U)) := by rw [eq, Store.put_val_self]
  have hρ : p.val.val ρ = some (.view V) := by rw [eq, Store.put_val_ne _ _ hr, hv]
  obtain ⟨m, z, hm, take⟩ := borrow_exists (Finset.mem_insert_self i F) he hρ (insert n D)
  refine ⟨n, m, z, ?_, ?_, _, give, take⟩
  · intro e
    exact Finset.disjoint_left.mp hm (by simp [e]) (Finset.mem_insert_self n D)
  rw [Finset.disjoint_insert_left]
  exact ⟨Finset.disjoint_singleton_left.mp hd, hm.mono_right (Finset.subset_insert _ _)⟩

/-- The lock receives T ⊔ U and the receiver receives V ⊔ (T ⊔ U).
No histories change. A sender distinct from both keys keeps its view. -/
theorem delivery_store (hr : ρ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hv : w.val.val ρ = some (.view V))
    (ex : Delivery g i τ ρ w F C B z) :
    z.2 = Free.some (F.erase i) ∧
      z.1.val = (w.val.put (g.key i) (some (.view (T ⊔ U)))).put ρ (some (.view (V ⊔ (T ⊔ U)))) := by
  obtain ⟨⟨p, G⟩, give, take⟩ := ex
  obtain ⟨_, rfl, _, _, _, _, _, _, st⟩ := return_exit give
  obtain ⟨_, hf, _, _, _, _, _, _, st'⟩ := borrow_exit take
  have he : (insert i F).erase i = F.erase i := by ext j; simp
  have eq := (copyJoin_store hu ht st).2
  have hl : p.val.val (g.key i) = some (.view (T ⊔ U)) := by rw [eq, Store.put_val_self]
  have hρ : p.val.val ρ = some (.view V) := by rw [eq, Store.put_val_ne _ _ hr, hv]
  exact ⟨by rw [hf, he], by rw [(copyJoin_store hl hρ st').2, eq]⟩

/-- A current writer publishes visibility to the reserved lock view. -/
theorem return_visible {b : El (g.sort i)} (hv : Visible w τ x H v)
    (ex : (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ) (w, Free.some F) C b y) :
    Visible y.1 (g.key i) x H v := by
  obtain ⟨_, _, _, _, _, _, ht, _, st⟩ := return_exit ex
  exact copyJoin_visible hv ht st

/-- A successful acquisition imports visibility at the receiver's
own key, even when its previous view was stale. -/
theorem borrow_visible (hv : Visible w (g.key i) x H v)
    (ex : (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) ρ) (w, Free.some F) B () z) :
    Visible z.1 ρ x H v := by
  obtain ⟨_, _, _, _, _, _, ht, _, st⟩ := borrow_exit ex
  exact copyJoin_visible hv ht st

/-- Every completed handoff enables a read of precisely the
released value. No other cell needs to be current. -/
theorem delivery_read {b : Val A} {D : Finset A} (hv : Visible w τ x H v)
    (ex : Delivery g i τ ρ w F C B z) :
    (∃ p, (lockMachine g.locks).Step (memOp El ⟨.read, (ρ, x)⟩) z D (Tree.ret b) p) ↔
      D = ∅ ∧ b = v := by
  obtain ⟨⟨p, G⟩, give, take⟩ := ex
  obtain rfl := (return_exit give).2.1
  obtain ⟨q, M⟩ := z
  obtain rfl := (borrow_exit take).2.1
  exact visible_read_iff (borrow_visible (return_visible hv give) take)

/-- Carry the very same guard heap from one private key to the
other. At the intermediate state the lock owns it and satisfies
its registered invariant. The external frame is unchanged. -/
theorem delivery_owned {k h j : Heap A} {f : WStore A (Val A)}
    (hk : k ∈ guard (g.inv i)) (sep : Disjoint k.dom h.dom)
    (hw : w ∈ star (star (star (scA τ (k.union h).val) (reserve (g.key i))) (scA ρ j.val)) {f})
    (ex : Delivery g i τ ρ w F C B z) :
    Join k j (k.union j) ∧
      (∃ p, (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ)
          (w, Free.some F) C (g.index i) (p, Free.some (insert i F)) ∧
        p ∈ star (star (star (scA τ h.val) (scA (g.key i) k.val ∩ g.locks.R i)) (scA ρ j.val)) {f} ∧
        (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) ρ) (p, Free.some (insert i F)) B () z) ∧
      z.1 ∈ star (star (scA τ h.val) (star (reserve (g.key i)) (scA ρ (k.union j).val))) {f} := by
  obtain ⟨⟨p, G⟩, give, take⟩ := ex
  obtain ⟨_, rfl, _, _, _, _, _, _, st⟩ := return_exit give
  obtain ⟨_, _, _, _, _, _, _, _, st'⟩ := borrow_exit take
  obtain ⟨_, f', ⟨_, reader, ⟨a, b, ha, hb, hab⟩, hr, hj⟩, hef, hf⟩ := hw
  obtain rfl := Set.mem_singleton_iff.mp hef
  obtain ⟨_, hrf, h₁⟩ := join_assoc hj hf
  obtain ⟨_, _, ⟨sender, lock, hs, hl, hsl⟩, hm⟩ :=
    copyJoin_owned (j := Heap.empty) sep ha hb hab h₁ st
  have eq : (k.union Heap.empty).val = k.val := funext fun _ => hunion_left rfl
  have hlock : lock ∈ scA (g.key i) k.val := eq ▸ hl
  have hreg : lock ∈ g.locks.R i := ⟨rfl, k.val, hk, hlock⟩
  obtain ⟨_, hr', h₂⟩ := join_assoc' hm hrf
  obtain ⟨_, hlr, h₃⟩ := join_assoc hsl hr'
  obtain ⟨_, hsf, h₄⟩ := join_assoc (join_comm h₃) h₂
  obtain ⟨hkj, pair, hpair, h₅⟩ :=
    copyJoin_owned (k := Heap.empty) (Finset.disjoint_empty_right _) hl hr hlr h₄ st'
  obtain ⟨_, hp, hend⟩ := join_assoc' h₅ hsf
  exact ⟨hkj, ⟨p, give, ⟨_, _, ⟨_, reader, ⟨sender, lock, hs, ⟨hlock, hreg⟩, hsl⟩,
    hr, hr'⟩, rfl, h₂⟩, take⟩, _, _, ⟨sender, pair, hs, hpair, join_comm hp⟩, rfl, hend⟩

/-- The unlocked history example with a reserved lock view. From
the same post-write state the reader can get either value directly.
Every delivery makes its next read at the same key return the new value. -/
theorem compare_delivery {l : A} (hn : τ ≠ ρ) (hx : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {f : WStore A (Val A)} (frame : Join (SeparationComparison.History.initial τ ρ x m) f w)
    (key : f.val.val l = some (.view T)) :
    let g := cellRegistry l x
    let M := lockMachine g.locks
    ∃ s, M.Step (memOp One ⟨.write, (τ, x, .num n)⟩) (w, Free.some ∅) ∅
        (Tree.ret ()) (s, Free.some ∅) ∧
      (∀ b : Val A, b = .num m ∨ b = .num n →
        ∃ t, M.Step (memOp One ⟨.read, (ρ, x)⟩) (s, Free.some ∅) ∅ (Tree.ret b) t) ∧
      (∃ C B z, Delivery g () τ ρ s ∅ C B z) ∧
      (∀ C B z, Delivery g () τ ρ s ∅ C B z → ∀ D b,
        (∃ t, M.Step (memOp One ⟨.read, (ρ, x)⟩) z D (Tree.ret b) t) ↔ D = ∅ ∧ b = .num n) := by
  let g := cellRegistry l x
  have hj : Join (initial {τ, ρ} (Heap.single x (.num m))) f.val w.val := frame
  have absent := ((Store.join_iff.mp hj).1 l).resolve_right (by rw [key]; exact Option.some_ne_none _)
  have hτ : l ≠ τ := fun e => by simp [e, initial] at absent
  have hρ : l ≠ ρ := fun e => by simp [e, initial] at absent
  have hₓ : l ≠ x := fun e => by simp [e, initial, hx.symm, hr.symm, Heap.single_val] at absent
  obtain ⟨s, _, _, hw, hs, hu, hv, seen, keep⟩ := writer_successor hn hx hr m n frame
  have ht := (keep l hτ hₓ).trans (Store.join_val (join_comm hj) key)
  obtain ⟨_, _, _, _, _, here⟩ := delivery_exists (g := g) (i := ()) (F := ∅) hρ.symm hu ht hv ∅
  refine ⟨s, (memory_step g _ _ _).mpr ⟨rfl, hw⟩, ?_, ⟨_, _, _, here⟩,
    fun _ _ _ ex _ _ => delivery_read seen ex⟩
  intro b hb
  obtain ⟨t, st⟩ := hs b hb
  exact ⟨(t, Free.some ∅), (memory_step g _ _ _).mpr ⟨rfl, st⟩⟩

end SSA.RALockTranslation.Proofs
