module

public import Silmaril.Prelude.LayoutTree.Named.Defs

/-! # C union declarations

An arm can itself be an array, struct or union. A tagged declaration
adds a separate leading member in an enclosing struct.
-/

@[expose] public section
namespace Silmaril.CUnion

variable {ι A : Type} {n : Nat}

def payload (arms : Fin n → CLayout.Ty ι) : CLayout.Record ι n :=
  ⟨.union, false, arms⟩

def tagged (tag : CLayout.Ty ι) (arms : Fin n → CLayout.Ty ι) : CLayout.Record ι 2 :=
  ⟨.struct, false, [tag, (payload arms).ty].get⟩

/-- The order of constructors determines indices. Numeric codes can be sparse. -/
structure Tags (κ : Type) (n : Nat) where
  value : Fin n → κ
  injective : Function.Injective value

def Tags.ofList {κ : Type} (xs : List κ) (h : xs.Nodup) : Tags κ xs.length :=
  ⟨xs.get, fun _ _ eq => Fin.ext (h.getElem_inj.mp eq)⟩

def Tags.index? {κ : Type} [DecidableEq κ] (t : Tags κ n) (code : κ) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (t.value i = code)

end Silmaril.CUnion
