/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Trisection.Statements
import Canon.Trisection.Proofs

example : type_of% @Trisection.exists_normalisation_isMove_invariant := @Trisection.exists_normalisation_isMove_invariant_proved
#print axioms Trisection.exists_normalisation_isMove_invariant_proved
