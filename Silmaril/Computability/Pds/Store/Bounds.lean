module

public import Silmaril.Computability.Pds.Store.Thms
import Silmaril.Proofs.Computability.Pds.Store.Bounds

public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation

abbrev CanonicalSizeCap := Proofs.Computability.Pds.Store.CanonicalSizeCap
abbrev PreparedTableInvariant := Proofs.Computability.Pds.Store.PreparedTableInvariant
abbrev PreparedRunCaps := Proofs.Computability.Pds.Store.PreparedRunCaps

theorem candidate_record_length_le := Proofs.Computability.Pds.Store.candidate_record_length_le

theorem edgeStore_length_le_of_subset := Proofs.Computability.Pds.Store.edgeStore_length_le_of_subset

theorem saturate_edgeStore_length_le := Proofs.Computability.Pds.Store.saturate_edgeStore_length_le

theorem prepared_table_cap := Proofs.Computability.Pds.Store.prepared_table_cap

theorem prepared_caps_table := Proofs.Computability.Pds.Store.prepared_caps_table

end Silmaril.Computability.Pds.Store

end
