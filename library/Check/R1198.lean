/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.Dichromatic.Statements
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariant

example : type_of% @Dichromatic.existsUnique_isInvariant := @Dichromatic.existsUnique_isInvariant_proved
#print axioms Dichromatic.existsUnique_isInvariant_proved
