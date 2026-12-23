/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Hyperbolic.Rigidity.Proofs.Closed

example : type_of% @Hyperbolic.exists_isometry_isRealizedBy_of_compactSpace := @Hyperbolic.exists_isometry_isRealizedBy_of_compactSpace_proved
#print axioms Hyperbolic.exists_isometry_isRealizedBy_of_compactSpace_proved
