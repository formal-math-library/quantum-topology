/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.BulkGap.Statements
import Canon.FurtherNotions.BulkGap.Proofs

example : type_of% @ComparisonTheorems.BulkGap.hasSpectralGap_iff_hasBulkGap := @ComparisonTheorems.BulkGap.hasSpectralGap_iff_hasBulkGap_proved
#print axioms ComparisonTheorems.BulkGap.hasSpectralGap_iff_hasBulkGap_proved
