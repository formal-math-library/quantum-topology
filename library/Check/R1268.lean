/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.OrthoschemeComplex.Statements
import Canon.Braid.OrthoschemeComplex.Proofs.Six

example : type_of% @Braid.orthoschemeComplex_isCATZero_six := @Braid.orthoschemeComplex_isCATZero_six_proved
#print axioms Braid.orthoschemeComplex_isCATZero_six_proved
