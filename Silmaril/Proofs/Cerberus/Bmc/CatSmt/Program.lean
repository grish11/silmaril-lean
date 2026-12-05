module

public import Silmaril.Proofs.Cerberus.Bmc.CatSmt.Eval

public section
namespace Silmaril.Cerberus.Bmc.CatSmt.Proofs

open Cat Silmaril.Logic.Smt

private inductive Matched {α β : Type} (R : α → β → Prop) : Except Error α → Except Error β → Prop
  | ok {a b} : R a b → Matched R (.ok a) (.ok b)
  | error (e : Error) : Matched R (.error e) (.error e)

private theorem Matched.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Except Error α} {y : Except Error β} {f : α → Except Error γ} {g : β → Except Error δ}
    (h : Matched R x y) (hf : ∀ a b, R a b → Matched S (f a) (g b)) :
    Matched S (x >>= f) (y >>= g) := by
  cases h with
  | ok h => exact hf _ _ h
  | error e => exact .error e

private inductive Shape {α β : Type} (R : α → β → Prop) : SimpleExpr α → SimpleExpr β → Prop
  | prim (r) : Shape R (.prim r) (.prim r)
  | ref {a b} : R a b → Shape R (.ref a) (.ref b)
  | inv {a b} : Shape R a b → Shape R (.inv a) (.inv b)
  | union {a b c d} : Shape R a b → Shape R c d → Shape R (.union a c) (.union b d)
  | inter {a b c d} : Shape R a b → Shape R c d → Shape R (.inter a c) (.inter b d)
  | seq {a b c d} : Shape R a b → Shape R c d → Shape R (.seq a c) (.seq b d)
  | diff {a b c d} : Shape R a b → Shape R c d → Shape R (.diff a c) (.diff b d)
  | identity (s) : Shape R (.identity s) (.identity s)
  | prod (s t) : Shape R (.prod s t) (.prod s t)
  | optional {a b} : Shape R a b → Shape R (.optional a) (.optional b)

private inductive Entries {α β : Type} (R : α → β → Prop) : BindingsOf α → BindingsOf β → Prop
  | nil : Entries R [] []
  | cons {name a b xs ys} : R a b → Entries R xs ys → Entries R ((name,a)::xs) ((name,b)::ys)

private theorem lookup_match {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (name : Name) : Matched R (BindingsOf.require xs name) (BindingsOf.require ys name) := by
  induction h with
  | nil => exact .error _
  | @cons k _ _ _ _ hr _ ih =>
    unfold BindingsOf.require
    simp only [List.lookup_cons]
    cases name == k
    · exact ih
    · exact .ok hr

private theorem lookup_some {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (name : Name) : (List.lookup name xs).isSome = (List.lookup name ys).isSome := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.lookup_cons]; split <;> first | rfl | exact ih

private theorem resolve_match {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (e : SimpleExpr Name) : Matched (Shape R) (e.resolve xs) (e.resolve ys) := by
  induction e <;> simp only [SimpleExpr.resolve]
  case prim r => exact .ok (.prim r)
  case ref x => exact (lookup_match h x).bind fun _ _ hr => .ok (.ref hr)
  case inv _ ih => exact ih.bind fun _ _ hr => .ok (.inv hr)
  case union _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.union h₁ h₂)
  case inter _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.inter h₁ h₂)
  case seq _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.seq h₁ h₂)
  case diff _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.diff h₁ h₂)
  case identity s => exact .ok (.identity s)
  case prod s t => exact .ok (.prod s t)
  case optional _ ih => exact ih.bind fun _ _ hr => .ok (.optional hr)

-- A common syntax tree with paired leaves lets the evaluation lemmas use the
-- reference-cell hypotheses, including after CAT prepares a binding.
private def project {α β : Type} (f : α → β) : SimpleExpr α → SimpleExpr β
  | .prim r => .prim r
  | .ref a => .ref (f a)
  | .inv e => .inv (project f e)
  | .union l r => .union (project f l) (project f r)
  | .inter l r => .inter (project f l) (project f r)
  | .seq l r => .seq (project f l) (project f r)
  | .diff l r => .diff (project f l) (project f r)
  | .identity s => .identity s
  | .prod l r => .prod l r
  | .optional e => .optional (project f e)

private theorem paired {α β : Type} {R : α → β → Prop} {x y} (h : @Shape α β R x y) :
    ∃ e : SimpleExpr {p : α × β // R p.1 p.2}, project (fun p => p.val.1) e = x ∧
      project (fun p => p.val.2) e = y := by
  induction h with
  | ref h => exact ⟨.ref ⟨(_, _), h⟩, rfl, rfl⟩
  | prim r => exact ⟨.prim r, rfl, rfl⟩
  | identity s => exact ⟨.identity s, rfl, rfl⟩
  | prod s t => exact ⟨.prod s t, rfl, rfl⟩
  | inv _ ih => obtain ⟨e, rfl, rfl⟩ := ih; exact ⟨.inv e, rfl, rfl⟩
  | optional _ ih => obtain ⟨e, rfl, rfl⟩ := ih; exact ⟨.optional e, rfl, rfl⟩
  | union _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.union l r, rfl, rfl⟩
  | inter _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.inter l r, rfl, rfl⟩
  | seq _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.seq l r, rfl, rfl⟩
  | diff _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.diff l r, rfl, rfl⟩

private theorem project_bounds {α β : Type} (f : α → β) (e : SimpleExpr α) :
    (project f e).bounds = e.bounds := by
  induction e <;> simp [project, SimpleExpr.bounds, *]

private theorem project_head {α β : Type} (f : α → β) (e : SimpleExpr α) :
    (project f e).stripHead = project f e.stripHead := by
  induction e with
  | seq l r ih _ => cases l <;> simp_all [project, SimpleExpr.stripHead]
  | _ => rfl

private theorem project_tail {α β : Type} (f : α → β) (e : SimpleExpr α) :
    (project f e).stripTail = project f e.stripTail := by
  induction e with
  | seq l r _ ih => cases r <;> simp_all [project, SimpleExpr.stripTail]
  | _ => rfl

private theorem project_simple {n : Nat} {α β : Type} (ι : Inputs n)
    (f : α → β) (g : β → FiniteGuarded.TermMatrix n) (e : SimpleExpr α) :
    simpleTerms ι g (project f e) = simpleTerms ι (g ∘ f) e := by
  induction e <;> simp [project, simpleTerms, *]

private theorem project_eval {n : Nat} {α β : Type} (η : Env n)
    (f : α → β) (g : β → Matrix n) (e : SimpleExpr α) :
    (project f e).eval η g = e.eval η (g ∘ f) := by
  induction e <;> simp [project, SimpleExpr.eval, *]

private def projectExpr {α β : Type} (f : α → β) : Expr α → Expr β
  | .simple e => .simple (project f e)
  | .plus e => .plus (project f e)
  | .star e => .star (project f e)

private theorem project_binding {n : Nat} {α β : Type} (ι : Inputs n)
    (f : α → β) (g : β → FiniteGuarded.TermMatrix n) (e : Expr α) :
    bindingTerms ι g (projectExpr f e) = bindingTerms ι (g ∘ f) e := by
  cases e <;> simp [projectExpr, bindingTerms, Expr.prepare, project_bounds, project_head,
    project_tail, exprTerms, project_simple]

private theorem project_evalBinding {n : Nat} {α β : Type} (η : Env n)
    (f : α → β) (g : β → Matrix n) (e : Expr α) :
    (projectExpr f e).evalBinding η g = e.evalBinding η (g ∘ f) := by
  cases e <;> simp [projectExpr, Expr.evalBinding, Expr.prepare, project_bounds, project_head,
    project_tail, Expr.eval, project_eval]

private theorem resolved_expr {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (e : Expr Name) : Matched (fun x y => ∃ t : Expr {p : α × β // R p.1 p.2},
      projectExpr (fun p => p.val.1) t = x ∧ projectExpr (fun p => p.val.2) t = y)
      (e.resolve xs) (e.resolve ys) := by
  cases e <;> simp only [Expr.resolve]
  case simple e => exact (resolve_match h e).bind fun _ _ hr =>
    let ⟨t, hl, hr⟩ := paired hr; .ok ⟨.simple t, congrArg Expr.simple hl, congrArg Expr.simple hr⟩
  case plus e => exact (resolve_match h e).bind fun _ _ hr =>
    let ⟨t, hl, hr⟩ := paired hr; .ok ⟨.plus t, congrArg Expr.plus hl, congrArg Expr.plus hr⟩
  case star e => exact (resolve_match h e).bind fun _ _ hr =>
    let ⟨t, hl, hr⟩ := paired hr; .ok ⟨.star t, congrArg Expr.star hl, congrArg Expr.star hr⟩

private theorem extend_match {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η)
    {xs ys} (hxy : Entries (CellEval Γ ρ) xs ys) (b : Binding) :
    Matched (Entries (CellEval Γ ρ)) (b.extend (bindingTerms ι id) xs)
      (b.extend (fun e => e.evalBinding η id) ys) := by
  simp only [Binding.extend, ← lookup_some hxy b.name]
  split
  · exact .error _
  split
  · exact .error _
  apply (resolved_expr hxy b.body).bind
  rintro _ _ ⟨t, rfl, rfl⟩
  apply Matched.ok
  apply Entries.cons _ hxy
  rw [project_binding, project_evalBinding]
  exact evalBinding h (fun p => p.property) t

private theorem fold_match {α β : Type} {R : α → β → Prop}
    {f : α → Binding → Except Error α} {g : β → Binding → Except Error β}
    (h : ∀ a b, R a b → ∀ k, Matched R (f a k) (g b k))
    (bs : List Binding) {x y} (hxy : R x y) : Matched R (bs.foldlM f x) (bs.foldlM g y) := by
  induction bs generalizing x y with
  | nil => exact .ok hxy
  | cons b bs ih => exact (h x y hxy b).bind fun _ _ hr => ih hr

private theorem map_match {α β γ δ : Type} {u : α → δ} {v : β → δ}
    {f : γ → Except Error α} {g : γ → Except Error β}
    (h : ∀ c, Matched (fun a b => u a = v b) (f c) (g c)) (cs : List γ) :
    Matched (fun xs ys => xs.map u = ys.map v) (cs.mapM f) (cs.mapM g) := by
  induction cs with
  | nil => exact .ok rfl
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (h c).bind fun _ _ hr => ih.bind fun _ _ hs => .ok (by simp [hr, hs])

private theorem bind_match {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η) (p : Program) :
    Matched (Entries (CellEval Γ ρ)) (p.bindWith (bindingTerms ι id)) (p.evalBindings η) := by
  simp only [Program.evalBindings, Program.bindWith]
  apply (fold_match (fun _ _ => extend_match h) p.bindings Entries.nil).bind
  intro xs ys hr
  have heq : (List.lookup .hb xs).isNone = (List.lookup .hb ys).isNone := by
    simp only [← Option.not_isSome, lookup_some hr .hb]
  rw [← heq]
  split
  · exact .error _
  · exact .ok hr

private theorem checks_match {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η) (p : Program) :
    Matched (fun ts bs => ts.map (Term.eval Γ ρ) = bs.map (some ∘ Val.bool))
      (compileChecks p ι) (p.evalChecks η) := by
  simp only [compileChecks, Program.evalChecks, Program.checkWith]
  apply (bind_match h p).bind
  intro xs ys hr
  apply map_match
  intro c
  simp only [Constraint.checkWith]
  apply (resolve_match hr c.body).bind
  rintro _ _ hs
  obtain ⟨e, rfl, rfl⟩ := paired hs
  apply Matched.ok
  simp only [Env.evalCheck, project_simple, project_eval]
  exact evalCheck (evalGuard h (evalSimple h (fun t => t.property) e)) c.kind

theorem evalChecks {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η) (p : Program) :
    (compileChecks p ι).map (List.map (Term.eval Γ ρ)) =
      (p.evalChecks η).map (List.map (some ∘ Val.bool)) := by
  have go {α β γ : Type} {f : α → γ} {g : β → γ} {x y}
      (hm : @Matched α β (fun a b => f a = g b) x y) : x.map f = y.map g := by
    cases hm with
    | error _ => rfl
    | ok heq => exact congrArg Except.ok heq
  exact go (checks_match h p)

end Silmaril.Cerberus.Bmc.CatSmt.Proofs
