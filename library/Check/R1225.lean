/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Hyperbolic.Rigidity.Proofs.FiniteVolume

example : type_of% @Hyperbolic.exists_isometry_isRealizedBy := @Hyperbolic.exists_isometry_isRealizedBy_proved
#print axioms Hyperbolic.exists_isometry_isRealizedBy_proved
