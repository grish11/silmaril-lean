module

public import Silmaril.SSA.LocalDivergence.Orbits.Thms

/-! Uniqueness of resource transfers in Neel Krishnaswami’s pool tables.
The argument with shares adapts his proof of preservation in PoolSafe.lean. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

variable {T T₁ T₂ : Tbl A W F} {r s p p₁ p₂ : Part A W F} {ℓ : A} {R : F}

theorem acquire_unique (h : TAct sem T p (.acquire ℓ r) T₁ p₁)
    (k : TAct sem T p (.acquire ℓ s) T₂ p₂) : r = s ∧ T₁ = T₂ ∧ p₁ = p₂ := by
  obtain ⟨c, _, x, hc, hj, ht, hx, hp, rfl⟩ := h.acquire_inv
  obtain ⟨d, _, y, hd, kj, kt, hy, kq, rfl⟩ := k.acquire_inv
  obtain ⟨hf, he⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans kt))
  obtain rfl := LockE.free.inj he
  obtain ⟨u, hu, _⟩ := cell_sub (Sub.of_join_right hj)
  have hh := cell_plain_of_set hj hx hu hc
  have e : x = y := (join_func hx (cell_flip_part hj hu (hc.trans hh.symm) true)).trans
    (join_func hy (cell_flip_part kj hu (hd.trans hh.symm) true)).symm
  subst y
  exact ⟨rfl, by rw [hf], join_func hp kq⟩

theorem release_unique (hg : T.Good sem) (h : TAct sem T p (.release ℓ r) T₁ p₁)
    (k : TAct sem T p (.release ℓ s) T₂ p₂) : r = s ∧ T₁ = T₂ ∧ p₁ = p₂ := by
  obtain ⟨c, _, _, hc, hj, ht, hr, hu, hp, rfl⟩ := h.release_inv
  obtain ⟨d, _, _, hd, kj, kt, hs, kv, kq, rfl⟩ := k.release_inv
  have hf := (Prod.mk.inj (Option.some.inj (ht.symm.trans kt))).1
  obtain ⟨x, hx, hjx⟩ := join_assoc hu hj
  obtain ⟨y, hy, kjy⟩ := join_assoc kv kj
  rw [← hf] at hs
  obtain rfl := hg.precise _ _ ht p r s hr hs (Sub.of_join_left hjx) (Sub.of_join_left kjy)
  obtain rfl := join_cancel (join_comm hjx) (join_comm kjy)
  obtain ⟨u, hu, _⟩ := cell_sub (Sub.of_join_right hx)
  have hh := (cell_sub_fml (Sub.of_join_right hx) hu).2 hc
  refine ⟨rfl, by rw [hf], ?_⟩
  exact (join_func hp (cell_flip_part hx hu (hc.trans hh.symm) false)).trans
    (join_func kq (cell_flip_part hy hu (hd.trans hh.symm) false)).symm

theorem create_unique (h : TAct sem T p (.newlock ℓ R r) T₁ p₁)
    (k : TAct sem T p (.newlock ℓ R s) T₂ p₂) : r = s ∧ T₁ = T₂ ∧ p₁ = p₂ := by
  obtain ⟨x, hf, _, hr, hj, hp, rfl⟩ := h.newlock_inv
  obtain ⟨y, _, _, hs, kj, kq, rfl⟩ := k.newlock_inv
  obtain rfl := hf _ _ _ hr hs (Sub.of_join_left hj) (Sub.of_join_left kj)
  obtain rfl := join_cancel (join_comm hj) (join_comm kj)
  exact ⟨rfl, rfl, join_func hp kq⟩

theorem destroy_unique (h : TAct sem T p (.destroy ℓ r) T₁ p₁)
    (k : TAct sem T p (.destroy ℓ s) T₂ p₂) : r = s ∧ T₁ = T₂ ∧ p₁ = p₂ := by
  obtain ⟨_, _, hj, ht, hp, rfl⟩ := h.destroy_inv
  obtain ⟨_, _, kj, kt, kq, rfl⟩ := k.destroy_inv
  obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans kt))
  obtain rfl := LockE.free.inj he
  obtain rfl := join_cancel hj kj
  exact ⟨rfl, rfl, join_func hp kq⟩

theorem join_unique (h : TAct sem T p (.join t r) T₁ p₁)
    (k : TAct sem T p (.join t s) T₂ p₂) : r = s ∧ T₁ = T₂ ∧ p₁ = p₂ := by
  obtain ⟨_, _, hj, ht, hp, rfl⟩ := h.join_inv
  obtain ⟨_, _, kj, kt, kq, rfl⟩ := k.join_inv
  obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans kt))
  obtain rfl := ThrE.stopped.inj he
  obtain rfl := join_cancel hj kj
  exact ⟨rfl, rfl, join_func hp kq⟩

theorem detach_unique (h : TAct sem T p (.detach t) T₁ p₁)
    (k : TAct sem T p (.detach t) T₂ p₂) : T₁ = T₂ ∧ p₁ = p₂ := by
  obtain ⟨_, _, hj, _, ht, _, rfl⟩ := h.detach_inv
  obtain ⟨_, _, kj, _, kt, _, rfl⟩ := k.detach_inv
  obtain rfl := (Prod.mk.inj (Option.some.inj (ht.symm.trans kt))).1
  exact ⟨rfl, join_cancel hj kj⟩

end SSA.LocalDivergence.Proofs
