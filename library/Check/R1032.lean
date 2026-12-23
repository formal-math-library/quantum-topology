/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.CassonGordonSignature.Statements
import Canon.Knot.CassonGordonSignature.Proofs

example : type_of% @Knot.exists_isMetabolizer_signature_eq_zero := @Knot.exists_isMetabolizer_signature_eq_zero_proved
#print axioms Knot.exists_isMetabolizer_signature_eq_zero_proved
