module

public import Silmaril.Prelude.PointerMeta.Full
public import Silmaril.Prelude.PointerMeta.Bytes
public import Silmaril.Prelude.LayoutTree.Normal.Evidence
import Silmaril.Prelude.LayoutTree.Thms
import Silmaril.Prelude.PointerMeta.ShapeThms

/-! Typed projections from the stored fields of a C record. -/

@[expose] public section
namespace Silmaril.ByteStruct

/-- One declaration, indexed by its position in the original record. -/
structure ReflectedField (T : Type) where
  name : String
  type : Type
  get : T → type

namespace ReflectedField

open ScalarABI (CScalar)
open LayoutTree (Tree)

variable {T : Type} {n : Nat}

abbrev structLike (ms : Fin n → ReflectedField T) : CReflect.StructLike T :=
  ⟨.ofFin n (fun i => (ms i).name) (fun i => (ms i).type)⟩

abbrev recordNames (ms : Fin n → ReflectedField T) (children : Fin n → LayoutTree.Names) :=
  LayoutTree.Names.fields n (fun i => (ms i).name) children

def group {A : Type} (abi : A) [ABI.Aligned abi CScalar]
    (ms : Fin n → ReflectedField T) (p : Bool) (tags : Fin n → CLayout.Ty CScalar)
    (children : Fin n → LayoutTree.Names) :
    CReflect.Group .struct (structLike ms).fields
      ((LayoutTree.resolve abi (.record .struct p n tags)).label (recordNames ms children)) where
  packed := p
  members i := .named (ms i).name ((LayoutTree.resolve abi (tags i)).label (children i))
  eq := by
    simp [LayoutTree.resolve, recordNames, Tree.label, CReflect.root]
    exact ⟨rfl, rfl⟩
  names _ := rfl

abbrev Evidence (P : Type → Type) (fs : List (ReflectedField T)) :=
  (i : Fin fs.length) → P (fs.get i).type

def Evidence.nil (P : Type → Type) (T : Type) : Evidence P ([] : List (ReflectedField T)) :=
  fun i => Fin.elim0 i

def Evidence.cons {P : Type → Type} (f : ReflectedField T) {fs : List (ReflectedField T)}
    (x : P f.type) (xs : Evidence P fs) : Evidence P (f :: fs) :=
  Fin.cases x xs

abbrev Evidence.AllFree {fs : List (ReflectedField T)} (xs : Evidence HasPointerInfo fs) : Prop :=
  ∀ i, (xs i).info = .free

theorem Evidence.nil_free (T : Type) : (nil HasPointerInfo T).AllFree :=
  fun i => Fin.elim0 i

theorem Evidence.cons_free (f : ReflectedField T) {fs : List (ReflectedField T)}
    (x : HasPointerInfo f.type) (xs : Evidence HasPointerInfo fs)
    (h : @PointerFree f.type x) (hs : xs.AllFree) : (cons f x xs).AllFree :=
  Fin.cases (@PointerFree.free _ x h) hs

theorem freeOfChildren (T : Type) [CReflect.HasShape T] [c : PointerMeta.Children T]
    (h : c.policy = .payloads) (hc : ∀ v i, (c.child v i).info = .free) : PointerFree T :=
  PointerFree.ofFree T ((PointerMeta.stored_payloads_free T h).2 hc)

open CReflect

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

/-- Test the original declarations once, without normalizing a named tree at every index. -/
theorem recordOnly (packed : Bool) (ts : List (CLayout.Ty CScalar)) (names : LayoutTree.Names)
    (h : ts.all CLayout.Ty.structOnly = true) :
    ((LayoutTree.resolve abi (.record .struct packed ts.length ts.get)).label names).ty.structOnly =
      true := by
  rw [Tree.label_ty, LayoutTree.resolve_ty]
  exact decide_eq_true fun i => (List.all_eq_true.mp h) _ (List.get_mem ts i)

/-- A selected child provider must agree with its declaration, including leaf IDs. -/
class Matches (U : Type) [CLayout.HasType U] [HasLayoutIn abi U]
    [HasLayoutTreeIn abi U CScalar] : Prop where
  eq : unlabel (LayoutTree.resolve abi (CLayout.HasType.ty U)) = unlabel (treeIn abi U)

instance (priority := low) (U : Type) [CLayout.HasType U] : Matches abi U := ⟨rfl⟩

instance (priority := low) (U : Type) [CLayout.HasType U] [LayoutTree.HasNames U] :
    @Matches _ abi _ U _ _ (LayoutTree.namedTreeIn abi U) :=
  @Matches.mk _ abi _ U _ _ (LayoutTree.namedTreeIn abi U) (unlabel_label _ _).symm

abbrev Checked (U : Type) (tag : CLayout.Ty CScalar) :=
  {r : Provider U CScalar (.explicit abi) // r.matches (LayoutTree.resolve abi tag)}

def checked (U : Type) [CLayout.HasType U] [HasLayoutIn abi U]
    [HasLayoutTreeIn abi U CScalar] [Matches abi U] :
    Checked abi U (CLayout.HasType.ty U) := ⟨.explicit abi, Matches.eq⟩

abbrev Table (ms : Fin n → ReflectedField T) (tags : Fin n → CLayout.Ty CScalar) :=
  (i : Fin n) → Checked abi (ms i).type (tags i)

def Table.nil (T : Type) : Table abi ([] : List (ReflectedField T)).get ([] : List (CLayout.Ty CScalar)).get :=
  fun i => Fin.elim0 i

def Table.cons (m : ReflectedField T) (tag : CLayout.Ty CScalar)
    {ms : List (ReflectedField T)} {ts : List (CLayout.Ty CScalar)} {h : ms.length = ts.length}
    (x : Checked abi m.type tag) (xs : Table abi ms.get (fun i => ts.get (i.cast h))) :
    Table abi (m :: ms).get (fun i => (tag :: ts).get (i.cast (congrArg Nat.succ h))) :=
  Fin.cases x xs

variable (ms : Fin n → ReflectedField T) (packed : Bool)
    (tags : Fin n → CLayout.Ty CScalar) (kids : Fin n → LayoutTree.Names) (table : Table abi ms tags)

def providers : FieldProviders (.explicit abi) CScalar (structLike ms).fields :=
  fun i => (table i).val

theorem agrees :
    (Binding.record (T := T) (group abi ms packed tags kids)).agrees T (providers abi ms tags table) :=
  ⟨rfl, fun i => (unlabel_label _ _).trans (table i).property⟩

end ReflectedField
end Silmaril.ByteStruct
