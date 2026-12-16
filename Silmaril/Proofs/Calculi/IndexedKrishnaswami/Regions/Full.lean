module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Naturality

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions

open _root_.SSA.Indexed.MLIR.Regions Silmaril.MLIR.Institution

variable {S : Vocabulary} {n l : Nat} {Γ : Fin n → S.Ty} {Δ : Fin l → S.Ty} {s : S.Ty}

private inductive Generated (Γ : Fin n → S.Ty) :
    {w : Wire S} → Term (target S) (data ∘ Γ) w → Prop where
  | plain {s : S.Ty} (t : Term S Γ s) : Generated Γ (direct t)
  | body {l : Nat} {Δ : Fin l → S.Ty} {s : S.Ty} (t : Term S Δ s) :
    Generated Γ (freeze (Θ := data ∘ Γ) t)

private theorem plain {u : Term (target S) (data ∘ Γ) (data s)} (h : Generated Γ u) :
    ∃ t, direct t = u := by
  suffices ∀ {w} {v : Term (target S) (data ∘ Γ) w}, Generated Γ v →
      w.arity = none → ∃ t : Term S Γ w.result, HEq (direct t) v by
    obtain ⟨t, ht⟩ := this h rfl
    exact ⟨t, eq_of_heq ht⟩
  intro w v hv hw
  cases hv with
  | plain t => exact ⟨t, HEq.rfl⟩
  | body t => cases hw

private theorem body {u : Term (target S) (data ∘ Γ) (arrow Δ s)} (h : Generated Γ u) :
    ∃ t, freeze t = u := by
  cases h with | body t => exact ⟨t, rfl⟩

private theorem assemble {a : OpArity true} {p : Prof S a} {out : S.Ty → Wire S}
    (encode : ∀ {s}, Term S Δ s → Term (target S) (data ∘ Γ) (out s))
    (decode : ∀ {s} {u : Term (target S) (data ∘ Γ) (out s)}, Generated Γ u → ∃ t, encode t = u)
    (v : Block (target S) (data ∘ Γ) (slot p out ∘ order a)) (hv : ∀ i, Generated Γ (v i)) :
    ∃ (args : Block S Δ p.operand) (bodies : ∀ r, Block S (p.param r) (p.yield r)),
      (fun i => children (p := p) (out := out) (V := Term (target S) (data ∘ Γ))
        (fun j => encode (args j)) (fun r j => freeze (bodies r j)) (order a i)) = v := by
  let V := Term (target S) (data ∘ Γ)
  let e := Equiv.piCongrLeft (fun k => V (slot p out k)) (order a)
  let y := e v
  have he j : y (order a j) = v j := congrFun (e.symm_apply_apply v) j
  have hy : ∀ k, Generated Γ (y k) := by
    intro k
    obtain ⟨j, rfl⟩ := (order a).surjective k
    rw [he]; exact hv j
  choose args ha using fun j => decode (hy (.inl j))
  choose bs hb using fun r j => body (hy (.inr ⟨r, j⟩))
  refine ⟨args, bs, funext fun j => Eq.trans ?_ (he j)⟩
  cases order a j with
  | inl j => exact ha j
  | inr x => exact hb x.1 x.2

private theorem generated {Θ : Fin n → (target S).Ty} {w : (target S).Ty} (u : Term (target S) Θ w)
    (h : Θ = data ∘ Γ) : Generated Γ (h ▸ u) := by
  revert Γ
  induction u using Term.rec <;> intro Γ h
  next i => cases h; exact .plain (.var i)
  next n Θ a p o args bs i ih _ =>
    cases h
    cases o with
    | proj Δ j =>
      have : i = 0 := Fin.eq_zero i
      subst i
      rw [show args = _ from funext fun k => Fin.elim0 k,
          show bs = _ from funext fun k => Fin.elim0 k]
      exact Generated.body (Γ := Γ) (Δ := Δ) (Term.var j)
    | call o h =>
      cases h
      obtain ⟨x, y, hx⟩ := assemble direct plain args (fun i => ih i rfl)
      rw [← hx, show bs = _ from funext fun k => Fin.elim0 k]
      exact .plain (.app o x y i)
    | lift Δ o h =>
      cases h
      obtain ⟨x, y, hx⟩ := assemble freeze body args (fun i => ih i rfl)
      rw [← hx, show bs = _ from funext fun k => Fin.elim0 k]
      exact .body (.app o x y i)

theorem direct_surjective : Function.Surjective (direct (S := S) (Γ := Γ) (s := s)) :=
  fun u => plain (generated u rfl)

theorem freeze_surjective : Function.Surjective (freeze (S := S) (Θ := data ∘ Γ) (Γ := Δ) (s := s)) :=
  fun u => body (generated u rfl)

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions
