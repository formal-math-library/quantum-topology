/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis.Statements
import Canon.QuantumGroup.LusztigCanonicalBasis.Proofs

example : type_of% @QuantumGroup.lusztig_canonical_basis_positivity := @QuantumGroup.lusztig_canonical_basis_positivity_proved
#print axioms QuantumGroup.lusztig_canonical_basis_positivity_proved
