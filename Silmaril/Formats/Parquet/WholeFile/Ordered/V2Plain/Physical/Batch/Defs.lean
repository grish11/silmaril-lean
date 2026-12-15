module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

open Silmaril.Relational RecursiveSchema

/-- Flat schema elements follow the root in footer order. An optional
leaf has one definition step and neither layout has a repeated ancestor. -/
def primitive (s : Scan.Schema String WholeFile.Kind) (i : Fin s.width) : Repeated.Leaf Tree.Physical.Kind :=
  let (name, k) := s.kind i
  let site : Site := ⟨⟨i.val + 1, [name]⟩, name, k.layout == .optional⟩
  ⟨site, kind k, (({} : Repeated.Context).enter site).steps, none⟩

def fields (s : Scan.Schema String WholeFile.Kind) : List (Repeated.Field Tree.Physical.Kind) :=
  (List.ofFn (primitive s)).map .leaf

/-- The Arrow source signature, before applying the converter's selection. -/
def signature (s : Scan.Schema String WholeFile.Kind) : Tree.Physical.Rows.Events.Signature :=
  ⟨s.width, fun i => (some (s.kind i).1, Binary.field (s.kind i))⟩

/-- Transport the actual Arrow selection without changing any ordinal. -/
def request {s : Scan.Schema String WholeFile.Kind} (p : Scan.Projection (signature s)) : Scan.Projection s :=
  ⟨p.width, p.index⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
