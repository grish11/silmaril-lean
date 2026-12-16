module

public import Silmaril.Prelude.CUnion.Defs
public meta import Lean.Meta.AppBuilder

/-! Build the lossless, codec-independent constructor decomposition. -/

public meta section
namespace Silmaril.CUnion.Derive
open Lean Meta

def fin (n : Nat) : Expr := mkApp (mkConst ``Fin) (mkNatLit n)

-- Build a dependent table. The same eliminator serves policies, selectors and proofs.
def table (u : Level) (p : Expr) : List Expr → MetaM Expr
  | [] => withLocalDeclD `i (fin 0) fun i =>
      mkLambdaFVars #[i] (mkApp2 (mkConst ``Fin.elim0 [u]) (mkApp p i) i)
  | a :: rest => do
      let n := mkNatLit rest.length
      let next ← withLocalDeclD `i (fin rest.length) fun i =>
        mkLambdaFVars #[i] (mkApp p (mkApp2 (mkConst ``Fin.succ) n i))
      return mkApp4 (mkConst ``Fin.cases [u]) n p a (← table u next rest)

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

def reflectedArms (name : Name) (ctors : List Name) : MetaM Expr := do
  let n := ctors.length
  let bs ← ctors.toArray.mapM branch
  let fields ← mkAppM ``List.get #[← mkListLit (mkSort 1) (bs.toList.map (·.fields))]
  let mk := mkApp4 (mkConst ``Arms.mk) (mkConst name) (mkNatLit n)
    (mkConst (name ++ `variant)) fields
  let mk := mkApp mk (← cases name 1 (← motive mk) (bs.map (·.get)))
  let mk := mkApp mk (← table 1 (← motive mk) (bs.toList.map (·.put)))
  let mk := mkApp mk (← cases name 0 (← motive mk) (bs.map (·.putGet)))
  -- The first inverse reduces on constructors. The second reduces on
  -- indices, using product eta to reassemble the original argument.
  let proofs ← (List.finRange n).mapM fun i =>
    withLocalDeclD `args (mkApp fields (toExpr i)) fun args => do
      let rhs := mkApp4 (mkConst ``Sigma.mk [0,0]) (fin n) fields (toExpr i) args
      mkLambdaFVars #[args] (← mkEqRefl rhs)
  let law ← table 0 (← motive mk) proofs
  return mkApp mk law

end Silmaril.CUnion.Derive
