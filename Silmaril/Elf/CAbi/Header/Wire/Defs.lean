module

public import Silmaril.Elf.CAbi.Header.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Defs
public import Silmaril.Prelude.Blob.Contents.Defs

/-! # ELF main header wire layouts

The layout is external to the untrusted identification bytes. For an unknown
EI_DATA, numeric slots hold raw little-endian lanes. Only `Recognized` permits
interpreting the slots according to the file's class and byte order.
See the [System V gABI](https://gabi.xinuos.com/elf/02-eheader.html).
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

/-- ELF32 narrows exactly the address and two offset slots. -/
structure Elf32_Ehdr where
  e_ident : EIdent
  e_type : BitVec 16
  e_machine : BitVec 16
  e_version : BitVec 32
  e_entry : BitVec 32
  e_phoff : BitVec 32
  e_shoff : BitVec 32
  e_flags : BitVec 32
  e_ehsize : BitVec 16
  e_phentsize : BitVec 16
  e_phnum : BitVec 16
  e_shentsize : BitVec 16
  e_shnum : BitVec 16
  e_shstrndx : BitVec 16
  deriving DecidableEq, Repr

inductive Layout where
  | elf32 | elf64
  deriving DecidableEq, Repr

/-- Reduce to a literal width during fixed-size byte instance search. -/
@[instance_reducible] def Layout.size : Layout → Nat
  | .elf32 => 52
  | .elf64 => headerSize

def Layout.tag : Layout → Byte
  | .elf32 => ELFCLASS32
  | .elf64 => ELFCLASS64

inductive ByteOrder where
  | little | big
  deriving DecidableEq, Repr

/-- The format advertised by the first six bytes. Success says nothing about
the presence of the remaining header bytes or the value of e_ehsize. -/
structure Format where
  layout : Layout
  order : ByteOrder
  deriving DecidableEq, Repr

def Format.size (fmt : Format) : Nat := fmt.layout.size

def Format.dataTag (fmt : Format) : Byte :=
  match fmt.order with
  | .little => ELFDATA2LSB
  | .big => ELFDATA2MSB

/-- Inspect only offsets 0 through 5. A sparse or truncated source may
return none at any position. Neither selector has a default. -/
def probeAt? (read : Nat → Option Byte) : Option Format := do
  guard (read 0 = some ELFMAG0 ∧ read 1 = some ELFMAG1 ∧
    read 2 = some ELFMAG2 ∧ read 3 = some ELFMAG3)
  let cls := read EI_CLASS
  let data := read EI_DATA
  let layout ← if cls = some ELFCLASS32 then some Layout.elf32
    else if cls = some ELFCLASS64 then some Layout.elf64 else none
  let order ← if data = some ELFDATA2LSB then some ByteOrder.little
    else if data = some ELFDATA2MSB then some ByteOrder.big else none
  return ⟨layout, order⟩

/-- A six-byte buffer suffices. Any suffix is ignored. -/
def probe? (bytes : ByteArray) : Option Format := probeAt? (byteAt bytes)

def Format.Matches (fmt : Format) (read : Nat → Option Byte) : Prop :=
  read 0 = some ELFMAG0 ∧ read 1 = some ELFMAG1 ∧
    read 2 = some ELFMAG2 ∧ read 3 = some ELFMAG3 ∧
    read EI_CLASS = some fmt.layout.tag ∧ read EI_DATA = some fmt.dataTag

/-- All fixed-layout records, including malformed selectors and nonzero padding. -/
inductive Shaped where
  | elf32 (raw : Elf32_Ehdr)
  | elf64 (raw : Elf64_Ehdr)
  deriving DecidableEq, Repr

namespace Shaped

def layout : Shaped → Layout
  | .elf32 _ => .elf32
  | .elf64 _ => .elf64

/-- Lossless common field access. ELF32 addresses and offsets are zero-extended. -/
def fields : Shaped → Elf64_Ehdr
  | .elf32 h =>
    ⟨h.e_ident, h.e_type, h.e_machine, h.e_version, h.e_entry.zeroExtend 64,
      h.e_phoff.zeroExtend 64, h.e_shoff.zeroExtend 64, h.e_flags, h.e_ehsize,
      h.e_phentsize, h.e_phnum, h.e_shentsize, h.e_shnum, h.e_shstrndx⟩
  | .elf64 h => h

def octets {bits : Nat} (big : Bool) (x : BitVec bits) : List UInt8 :=
  let xs := (PackedNat.ofBitVec x).toListLE
  if big then xs.reverse else xs

def body {bits : Nat} (big : Bool) (h : Elf64_Ehdr) (entry phoff shoff : BitVec bits) :
    List UInt8 :=
  octets big h.e_type ++ octets big h.e_machine ++ octets big h.e_version ++
    octets big entry ++ octets big phoff ++ octets big shoff ++ octets big h.e_flags ++
    octets big h.e_ehsize ++ octets big h.e_phentsize ++ octets big h.e_phnum ++
    octets big h.e_shentsize ++ octets big h.e_shnum ++ octets big h.e_shstrndx

def payload (big : Bool) : Shaped → List UInt8
  | .elf32 h => body big (fields (.elf32 h)) h.e_entry h.e_phoff h.e_shoff
  | .elf64 h => body big h h.e_entry h.e_phoff h.e_shoff

/-- Preserve every identification byte. EI_CLASS never resizes a slot. -/
def encode (h : Shaped) : List UInt8 :=
  let i := h.fields.e_ident
  i.toList.map UInt8.ofBitVec ++ h.payload (i.ei_data == ELFDATA2MSB)

def bytes (h : Shaped) : ByteArray := Blob.buffer h.encode

instance : Blob.Image Shaped := Blob.imageOfBytes bytes
instance : Blob.Bytes Shaped := Blob.Bytes.ofFn bytes

theorem out_eq_bytes (h : Shaped) : (Blob.toBlob h).out = h.bytes := by
  change (Blob.ofBytes h.bytes).out = h.bytes
  simp

def Recognized (h : Shaped) : Prop :=
  h.fields.e_ident.ei_class = h.layout.tag ∧
    (h.fields.e_ident.ei_data = ELFDATA2LSB ∨ h.fields.e_ident.ei_data = ELFDATA2MSB)

/-- Fixed-header validity only. Padding is retained and ignored as by gABI readers.
No table, file bounds, object-type or machine policy is implicit. -/
def Valid (h : Shaped) : Prop :=
  h.Recognized ∧ HasMagic h.fields ∧ h.fields.e_ident.ei_version = EV_CURRENT ∧
    h.fields.e_version = 1 ∧ h.fields.e_ehsize.toNat = h.layout.size

/-- The System V identification and target used by the Linux pilot. OSABI 0
alone gives no evidence of the producing or consuming operating system. -/
def SystemVTarget (h : Shaped) : Prop :=
  h.fields.e_ident.ei_class = ELFCLASS64 ∧ h.fields.e_ident.ei_data = ELFDATA2LSB ∧
    IsX86_64 h.fields ∧ h.fields.e_ident.ei_osabi = ELFOSABI_SYSV ∧
    h.fields.e_ident.ei_abiversion = 0

def LinuxX86_64SysV (h : Shaped) : Prop := h.layout = .elf64 ∧ h.SystemVTarget

instance (h : Shaped) : Decidable h.Recognized := by unfold Recognized; infer_instance
instance (h : Shaped) : Decidable h.Valid := by unfold Valid; infer_instance
instance (h : Shaped) : Decidable h.SystemVTarget := by unfold SystemVTarget; infer_instance
instance (h : Shaped) : Decidable h.LinuxX86_64SysV := by unfold LinuxX86_64SysV; infer_instance

/-- A checked segment at offset zero. A file may continue after the header. -/
def Prefix (h : Shaped) (file : Blob) : Prop :=
  Blob.segment ⟨0, h.layout.size⟩ file (Blob.toBlob h)

end Shaped
end Silmaril.Elf.CAbi.Header
