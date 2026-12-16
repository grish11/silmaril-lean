module

public import Silmaril.Prelude.CReflect.Geometry

/-! # Typed certificates over positional bindings -/

@[expose] public section
namespace Silmaril.CReflect

open LayoutTree (Tree)
variable {ι A : Type} {s : Slots} {sh : Shape} {t : Tree ι}

/-- A default record may select an explicit ABI for its children. -/
inductive Profile where
  | default
  | explicit {A : Type} (abi : A)

/-- Capture both dictionaries. Agreement is checked against this particular provider. -/
inductive Provider (T ι : Type) : Profile → Type 1 where
  | default [HasLayout T] [HasLayoutTree T ι] : Provider T ι .default
  | explicit {A : Type} (abi : A) [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι] :
      Provider T ι (.explicit abi)

variable {p : Profile} {T : Type}

def Provider.tree : {p : Profile} → Provider T ι p → Tree ι
  | _, @Provider.default _ _ l h => @treeOf T ι l h
  | _, @Provider.explicit _ _ _ abi l h => @treeIn _ abi T ι l h

def Provider.layout : {p : Profile} → Provider T ι p → Layout
  | _, @Provider.default _ _ l _ => @layoutOf T l
  | _, @Provider.explicit _ _ _ abi l _ => @layoutIn _ abi T l

/-- Compare all resolved leaves and storage, ignoring display labels. -/
def unlabel : Tree ι → Tree ι
  | .leaf id l => .leaf id l
  | .named _ inner => unlabel inner
  | .array elem n => .array (unlabel elem) n
  | .record kind packed n ms => .record kind packed n fun j => unlabel (ms j)

abbrev Provider.matches (r : Provider T ι p) (node : Tree ι) : Prop :=
  unlabel node = unlabel r.tree

def Product.member (x : Product s t) (i : s.Index) : Tree ι :=
  match x with
  | .direct _ => t
  | .record g => g.member i

def tuple : List Type → Type
  | [] => Unit
  | [X] => X
  | X :: Y :: xs => X × tuple (Y :: xs)

def Slots.tuple (s : Slots) : Type := CReflect.tuple (List.ofFn fun j => s.type (s.fromFin j))

abbrev FieldProviders (p : Profile) (ι : Type) (s : Slots) :=
  (i : s.Index) → Provider (s.type i) ι p

/-- An arm either names an independently laid-out type or groups its declared fields. -/
structure ArmProviders (p : Profile) (ι : Type) (sh : Shape) where
  fields : (v : sh.variants.Index) → FieldProviders p ι (sh.fields v)
  variant : (v : sh.variants.Index) → Option (Provider (sh.variants.type v) ι p) := fun _ => none

def Alternatives.agrees (a : Alternatives sh t) (r : ArmProviders p ι sh) : Prop :=
  (∀ v i, (r.fields v i).matches ((a.products v).member i)) ∧
  ∀ v, match r.variant v with
    | some ref => ref.matches (a.group.member v)
    | none => sh.variants.type v = (sh.fields v).tuple

/-- The explicit family against which a binding is certified. -/
def Binding.Providers (p : Profile) : {sh : Shape} → {t : Tree ι} → Binding sh t → Type 1
  | _, _, .record (fields := fs) _ => FieldProviders p ι fs
  | sh, _, .union _ => ArmProviders p ι sh
  | sh, _, .tagged Tag _ _ => Provider Tag ι p × ArmProviders p ι sh
  | _, _, .enum Code => Provider Code ι p

def Binding.agrees (T : Type) : (b : Binding sh t) → b.Providers p → Prop
  | .record (T := X) g, r => X = T ∧ ∀ i, (r i).matches (g.member i)
  | .union arms, r => arms.agrees r
  | .tagged _ outer arms, r => r.1.matches (outer.member 0) ∧ arms.agrees r.2
  | .enum _, r => r.matches t

class CTypeLike (T : Type) (ι : outParam Type)
    [HasShape T] [HasLayout T] [HasLayoutTree T ι] [HasBinding T ι] where
  profile : Profile
  providers : (bindingOf T).Providers profile
  agrees : (bindingOf T).agrees T providers

class CTypeLikeIn (abi : A) (T : Type) (ι : outParam Type)
    [HasShape T] [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι] [HasBindingIn abi T ι] where
  providers : (bindingIn abi T).Providers (.explicit abi)
  agrees : (bindingIn abi T).agrees T providers

end Silmaril.CReflect
