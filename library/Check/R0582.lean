/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.Broda.Statements
import Canon.QuantumInvariant.Broda.Proofs

example : type_of% @Broda.isInvariant_iff_of_hasTrivialMugerCenter := @Broda.isInvariant_iff_of_hasTrivialMugerCenter_proved
#print axioms Broda.isInvariant_iff_of_hasTrivialMugerCenter_proved
