/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Hyperbolic.Rigidity.Proofs.Uniqueness

example : type_of% @Hyperbolic.isometry_eq_of_isRealizedBy := @Hyperbolic.isometry_eq_of_isRealizedBy_proved
#print axioms Hyperbolic.isometry_eq_of_isRealizedBy_proved
