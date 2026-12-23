/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.Dichromatic.Statements
import Canon.QuantumInvariant.Dichromatic.Proofs.CraneYetter

example : type_of% @Dichromatic.isInvariant_id_iff_stateSum := @Dichromatic.isInvariant_id_iff_stateSum_proved
#print axioms Dichromatic.isInvariant_id_iff_stateSum_proved
