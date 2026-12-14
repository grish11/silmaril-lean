module

public import Generated.LeanHdd.SqliteS4096
public import Silmaril.Machine.HDD.Blob.Thms
import Silmaril.Prelude.Bytes.Elab.Defs

/-! The whole pinned shared object, including file-only sections. Run beside the checked
producer output with the generated store on LEAN_PATH. -/

@[expose] public section
namespace Generated.LeanHdd.SqliteS4096

open Silmaril

set_option maxRecDepth 20000

kbytes_def elfBytes from_file "libsqlite3.so"

noncomputable def elfBlob : Blob := Blob.toBlob elfBytes

theorem logicalBytes : file.readRange 0 file.byteLength ≈ elfBytes :=
  KBytes.toList_eq_of_beq _ _ (by decide +kernel)

theorem soleImage : Blob.CanonImage file elfBlob :=
  file.canonImage_of_equiv logicalBytes

theorem elfBlob_length : Blob.length elfBlob = 1208128 :=
  Blob.DynSized.size_eq soleImage.mem

#print axioms soleImage
#print axioms elfBlob_length

end Generated.LeanHdd.SqliteS4096
