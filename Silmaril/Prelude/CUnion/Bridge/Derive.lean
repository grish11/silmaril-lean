module

public import Silmaril.Prelude.CUnion.Bridge.Defs
public import Silmaril.Prelude.CUnion.Derive

/-! Derive a typed decomposition after `c_union`. No representation instance is installed. -/

public meta section
namespace Silmaril.CUnion.Bridge
open Lean Meta

syntax (name := c_union_bridge) "c_union_bridge" : attr

private def emit (name : Name) (value : Expr) (params : List Name := []) : MetaM Unit := do
  if (← getEnv).contains name then throwError "name '{privateToUserName name}' already exists"
  let type ← inferType value
  withExporting (isExporting := !isPrivateName name) do
    addAndCompile (.defnDecl { name, type, value, levelParams := params,
                               safety := .safe, hints := .abbrev })

private def fin (n : Nat) : Expr := mkApp (mkConst ``Fin) (mkNatLit n)

-- Build a dependent table. The same eliminator serves policies, selectors and proofs.
private def table (u : Level) (p : Expr) : List Expr → MetaM Expr
  | [] => withLocalDeclD `i (fin 0) fun i =>
      mkLambdaFVars #[i] (mkApp2 (mkConst ``Fin.elim0 [u]) (mkApp p i) i)
  | a :: rest => do
      let n := mkNatLit rest.length
      let next ← withLocalDeclD `i (fin rest.length) fun i =>
        mkLambdaFVars #[i] (mkApp p (mkApp2 (mkConst ``Fin.succ) n i))
      return mkApp4 (mkConst ``Fin.cases [u]) n p a (← table u next rest)

private def byArm (name : Name) (ctors : List Name) : MetaM Unit := do
  let u := Level.param `u
  let n := ctors.length
  let value ← withLocalDecl `P .implicit (← mkArrow (fin n) (mkSort u)) fun p => do
    let mut type ← withLocalDeclD `i (fin n) fun i => mkForallFVars #[i] (mkApp p i)
    for i in (List.finRange n).reverse do
      let key := (ctors.get i).replacePrefix name .anonymous
      let label := key.replacePrefix key.getRoot (key.getRoot.appendBefore "on_")
      type := mkForall label .default (mkApp p (toExpr i)) type
    forallBoundedTelescope type (some n) fun xs _ => do
      mkLambdaFVars (#[p] ++ xs) (← table u p xs.toList)
  emit (name ++ `byArm) value [`u]

private structure Branch where
  fields : Expr
  get : Expr
  put : Expr
  putGet : Expr

-- Singleton fields stay unwrapped. Tuples associate to the right.
private def branch (ctor : Name) : MetaM Branch := do
  forallTelescope (← getConstInfoCtor ctor).type fun xs _ => do
    let mut tuple := xs.back?.getD (mkConst ``Unit.unit)
    for x in xs.pop.toList.reverse do
      tuple ← mkAppM ``Prod.mk #[x, tuple]
    let fields ← inferType tuple
    let put ← withLocalDeclD `args fields fun args => do
      let mut tail := args
      let mut result := mkConst ctor
      for i in [:xs.size] do
        if i + 1 == xs.size then
          result := mkApp result tail
        else
          result := mkApp result (← mkAppM ``Prod.fst #[tail])
          tail ← mkAppM ``Prod.snd #[tail]
      mkLambdaFVars #[args] result
    let refl ← mkEqRefl (mkAppN (mkConst ctor) xs)
    return ⟨fields, ← mkLambdaFVars xs tuple, put, ← mkLambdaFVars xs refl⟩

private def cases (name : Name) (u : Level) (motive : Expr) (alts : Array Expr) : MetaM Expr :=
  withLocalDeclD `x (mkConst name) fun x =>
    mkLambdaFVars #[x] (mkAppN (mkApp2 (mkConst (mkCasesOnName name) [u]) motive x) alts)

-- Read the required dependent motive directly from the next field of Arms.mk.
private def motive (partialApp : Expr) : MetaM Expr := do
  let type ← whnf (← inferType partialApp)
  forallBoundedTelescope type.bindingDomain! (some 1) fun xs body => mkLambdaFVars xs body

-- Use the generated records and table verbatim. The caller supplies every
-- policy. Elaboration checks the placement equalities for an arbitrary ABI.
private def frame (name : Name) : Elab.Term.TermElabM Unit := do
  let t := mkCIdent name
  let variant := mkCIdent (name ++ `variant)
  let arms := mkCIdent (name ++ `arms)
  let payload := mkCIdent (name ++ `payload)
  let record := mkCIdent (name ++ `record)
  let kind ← mkAppM ``CLayout.Record.kind #[mkConst (name ++ `record)]
  let body ← if ← isDefEq kind (mkConst ``CLayout.Kind.union) then
    `(fun {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
        (p : Arms.Policies $arms (CLayout.Record.layout $payload abi)) =>
        (Frame.ofUnion (CLayout.Record.layout $payload abi) rfl $variant (Arms.active $arms p) :
          Frame $t (layoutIn abi $t)))
  else
    let tags := mkCIdent (name ++ `tags)
    let tagType ← inferType (mkConst (name ++ `tags))
    unless tagType.isAppOfArity ``Tags 2 do
      throwError "c_union_bridge expected a checked tag table"
    let code ← Elab.Term.exprToSyntax tagType.getAppArgs[0]!
    `(fun {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
        (p : Arms.Policies $arms (CLayout.Record.layout $payload abi))
        (tag : LayoutRep.Fixed $code ((CLayout.Record.layout $record abi).member 0)) =>
        (Frame.ofTagged (CLayout.Record.layout $payload abi) rfl $variant (Arms.active $arms p)
          (CLayout.Record.layout $record abi) rfl rfl (tag.comap (Tags.value $tags ∘ $variant)) :
          Frame $t (layoutIn abi $t)))
  let value ← Elab.Term.withoutErrToSorry <| Elab.Term.elabTerm body none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  emit (name ++ `unionFrame) (← instantiateMVars value)

private def generate (name : Name) : MetaM Unit := do
  let ind ← getConstInfoInduct name
  let env ← getEnv
  unless env.contains (name ++ `variant) && env.contains (name ++ `payload) &&
      env.contains (name ++ `record) && !ind.isRec && ind.numParams == 0 &&
      ind.numIndices == 0 && ind.levelParams.isEmpty && !ind.ctors.isEmpty do
    throwError "c_union_bridge requires a declaration already derived with c_union"
  let n := ind.ctors.length
  let choose := name ++ `byArm
  byArm name ind.ctors
  let bs ← ind.ctors.toArray.mapM branch
  let fields ← mkAppM ``List.get #[← mkListLit (mkSort 1) (bs.toList.map (·.fields))]
  let mk := mkApp4 (mkConst ``Arms.mk) (mkConst name) (mkNatLit n)
    (mkConst (name ++ `variant)) fields
  let mk := mkApp mk (← cases name 1 (← motive mk) (bs.map (·.get)))
  let mk := mkApp mk (mkAppN (mkApp (mkConst choose [1]) (← motive mk)) (bs.map (·.put)))
  let mk := mkApp mk (← cases name 0 (← motive mk) (bs.map (·.putGet)))
  -- The first inverse reduces on constructors. The second reduces on
  -- indices, using product eta to reassemble the original argument.
  let proofs ← (List.finRange n).mapM fun i =>
    withLocalDeclD `args (mkApp fields (toExpr i)) fun args => do
      let rhs := mkApp4 (mkConst ``Sigma.mk [0,0]) (fin n) fields (toExpr i) args
      mkLambdaFVars #[args] (← mkEqRefl rhs)
  let law := mkAppN (mkApp (mkConst choose [0]) (← motive mk)) proofs.toArray
  emit (name ++ `arms) (mkApp mk law)
  Elab.Term.TermElabM.run' (frame name)

initialize registerBuiltinAttribute {
  name := `c_union_bridge
  descr := "derive lossless typed fields and an explicit policy table for a C union"
  applicationTime := .afterCompilation
  add := fun name _ kind => do
    unless kind == .global do throwError "c_union_bridge must be global"
    let saved ← Core.saveState
    try MetaM.run' (generate name)
    catch e =>
      saved.restore
      throw e
}

end Silmaril.CUnion.Bridge
