module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Reserve

/-! Framing the reserve and cashing whole lock or handle tokens. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
local notation "K" => Tok 𝔸 (ThrModel.Fml (thr 𝔸))
local notation "V" => Owned 𝔸
local notation "Rsrc" => Part 𝔸 (Heap 𝔸) (ThrModel.Fml (thr 𝔸))

local infixl:70 " ⋆ " => SepAlg.star

scoped instance : Std.Commutative (star (W := V)) where
  comm _ _ := Set.ext fun _ => ⟨fun ⟨u, v, i, j, h⟩ => ⟨v, u, j, i, join_comm h⟩,
    fun ⟨u, v, i, j, h⟩ => ⟨v, u, j, i, join_comm h⟩⟩

scoped instance : Std.Associative (star (W := V)) where
  assoc P Q R := Set.ext fun _ => by
    constructor
    · rintro ⟨_, c, ⟨a, b, i, j, t⟩, k, h⟩
      obtain ⟨v, u, w⟩ := join_assoc t h
      exact ⟨a, v, i, ⟨b, c, j, k, u⟩, w⟩
    · rintro ⟨a, _, i, ⟨b, c, j, k, t⟩, h⟩
      obtain ⟨v, u, w⟩ := join_assoc' h t
      exact ⟨v, c, ⟨a, b, i, j, u⟩, k, w⟩

variable {Γ : Ctx sig} {γ : (model 𝔸).env Γ} {f v w : Owned 𝔸} {s : State 𝔸}
  {U Z : Set (Owned 𝔸)} {k : Kind} {a : 𝔸} {R : (thr 𝔸).Fml}

theorem united (j : Join f v w) : {f} ⋆ {v} = {w} :=
  Set.ext fun _ => ⟨fun ⟨_, _, rfl, rfl, i⟩ => join_func i j, fun e => e.symm ▸ ⟨_, _, rfl, rfl, j⟩⟩

theorem zero (P : Set V) : P ⋆ {emp} = P := Set.ext fun _ =>
  ⟨fun ⟨u, _, i, rfl, j⟩ => (join_func (join_emp u) j) ▸ i, fun i => ⟨_, _, i, rfl, join_emp _⟩⟩

def Covers (f : V) (z : Box 𝔸) : Prop :=
  ∃ v, Reserve v z.tok ∧ Join f v z.frame

def At (γ : (I).env Γ) (f : V) (P : Set V) (s : State 𝔸) :=
  ∃ z, Covers f z ∧ Here γ z P s

def Books (D : World 𝔸) (w : V) (P : Set V) :=
  D.Knows w ∧ ∃ v, Reserve v w.1.2 ∧ w ∈ P ⋆ {v}

theorem at_iff : At γ f U s ↔ s.1.Knows γ ∧ ∃ w : V, w.1.1 = s.2 ∧ Books s.1 w (U ⋆ {f}) := by
  constructor
  · rintro ⟨z, ⟨v, k, j⟩, h, m, u, i, t⟩
    obtain ⟨g, p, q⟩ := join_assoc' t j
    exact ⟨h, z.full s, rfl, m, v, k, g, v, ⟨u, f, i, rfl, p⟩, rfl, q⟩
  · rintro ⟨h, ⟨⟨_, tok⟩, obs⟩, rfl, m, v, k, _, _, ⟨u, _, i, rfl, j⟩, rfl, t⟩
    obtain ⟨g, p, q⟩ := join_assoc j t
    exact ⟨⟨tok, obs, g⟩, ⟨_, k, p⟩, h, m, u, i, q⟩

def asset (k : Kind) (a : 𝔸) (R : (T).Fml) : V :=
  (((cost k a).1.1, (ticket k a R).1.2), .none)

theorem combines (k : Kind) (a : 𝔸) (R : (T).Fml) : Join (cost k a) (ticket k a R) (asset k a R) := by
  cases k <;> exact ⟨⟨join_emp _, join_comm (join_emp _)⟩, join_emp _⟩

variable {D : World 𝔸}

theorem Books.cash (h : Books D w ({ticket k a R} ⋆ U)) :
    ∃ y, Join y (asset k a R) w ∧ Books D y (due k R ⋆ U) := by
  obtain ⟨m, v, g, n⟩ := h
  have b : Backed k a R v w.1.2 := by
    obtain ⟨_, _, ⟨_, _, rfl, _, j⟩, _, i⟩ := n
    have t := (Sub.of_join_left j.1).trans (Sub.of_join_left i.1)
    cases k with
    | handle => exact g.handle (hdl_sub t)
    | lock => exact (g.lock (cell_full_sub t)).2
  obtain ⟨u, x, p, r, q, j, t⟩ := b
  obtain ⟨_, d, rfl, e, l⟩ := q
  have mix : {ticket k a R} ⋆ U ⋆ {v} = ({d} ⋆ U ⋆ {u}) ⋆ {asset k a R} := by
    rw [← united j, ← united l, ← united (combines k a R)]
    ac_rfl
  rw [mix] at n
  obtain ⟨y, _, ⟨c, _, ⟨_, z, rfl, hz, i⟩, rfl, f⟩, rfl, a'⟩ := n
  have eq := join_cancel t a'.1.2
  exact ⟨y, a', known_part a' m, _, eq ▸ r, c, _, ⟨_, z, e, hz, i⟩, rfl, f⟩

theorem Books.issue (h : Books D w (due k R ⋆ U)) {w' : V}
    (j : Join w (asset k a R) w') (m : D.Knows w') : Books D w' ({ticket k a R} ⋆ U) := by
  obtain ⟨_, v, g, n⟩ := h
  have l : w' ∈ due k R ⋆ U ⋆ {v} ⋆ {asset k a R} := ⟨w, _, n, rfl, j⟩
  have mix : due k R ⋆ U ⋆ {v} ⋆ {asset k a R} = ({ticket k a R} ⋆ U) ⋆ ({v} ⋆ fund k a R) := by
    rw [← united (combines k a R), fund]
    ac_rfl
  rw [mix] at l
  obtain ⟨x, u, t, ⟨_, p, rfl, q, i⟩, e⟩ := l
  exact ⟨m, u, .add g q i j.1.2, x, u, t, rfl, e⟩

end SSA.HeapTest.Locks
