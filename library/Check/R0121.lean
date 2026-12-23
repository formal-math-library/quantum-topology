/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.MullerBasis.Statements
import Canon.Skein.MullerBasis.Proofs

example : type_of% @Skein.mullerBasis_linearIndependent_and_span := @Skein.mullerBasis_linearIndependent_and_span_proved
#print axioms Skein.mullerBasis_linearIndependent_and_span_proved
