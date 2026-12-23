/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LieSuper.Duflo.Statements
import Canon.LieSuper.Duflo.Proofs

example : type_of% @LieSuper.dufloKirillov_mul := @LieSuper.dufloKirillov_mul_proved
#print axioms LieSuper.dufloKirillov_mul_proved
