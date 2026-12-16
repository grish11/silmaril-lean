module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Standard

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions

open _root_.SSA.Indexed.MLIR.Regions Silmaril.MLIR.Institution

variable {S : Vocabulary} {n l : Nat} {Γ : Fin n → S.Ty} {Θ : Fin l → Wire S}
    {s : S.Ty} (M : Model S)

theorem denote_freeze (t : Term S Γ s) (x : Assignment (carrier M) Θ) :
    (freeze t).denote (standard M) x = t.denote M := by
  induction t with
  | var i => rfl
  | @app n Γ a p o args bodies i ih hb =>
    let y k := (children (V := Term (target S) Θ) (p := p) (out := arrow Γ)
      (fun j => freeze (args j)) (fun r j => freeze (bodies r j)) k).denote (standard M) x
    funext env
    change M.op o (fun j => read (V := carrier M) (p := p) (out := arrow Γ) rfl
      (fun u => y (order a u)) (.inl j) env)
      (fun r params j => read (V := carrier M) (p := p) (out := arrow Γ) rfl
        (fun u => y (order a u)) (.inr ⟨r, j⟩) params) i = _
    simp only [read_order (V := carrier M) y]
    exact congrArg₂ (fun u v => M.op o u v i) (funext fun j => congrFun (ih j) env)
      (funext fun r => funext fun z => funext fun j => congrFun (hb r j) z)

theorem denote_direct (t : Term S Γ s) (x : Assignment M.carrier Γ) :
    (direct t).denote (standard M) x = t.denote M x := by
  induction t with
  | var i => rfl
  | @app n Γ a p o args bodies i ih _ =>
    let y k := (children (V := Term (target S) (data ∘ Γ)) (p := p) (out := data)
      (fun j => direct (args j)) (fun r j => freeze (bodies r j)) k).denote (standard M) x
    change M.op o (fun j => read (V := carrier M) (p := p) (out := data) rfl
      (fun u => y (order a u)) (.inl j))
      (fun r params j => read (V := carrier M) (p := p) (out := data) rfl
        (fun u => y (order a u)) (.inr ⟨r, j⟩) params) i = _
    simp only [read_order (V := carrier M) y]
    exact congrArg₂ (fun u v => M.op o u v i) (funext fun j => ih j x)
      (funext fun r => funext fun z => funext fun j =>
        congrFun (denote_freeze M (Θ := data ∘ Γ) (bodies r j) x) z)

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions
