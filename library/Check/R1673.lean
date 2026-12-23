/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Hyperbolic.VirtualProperties.Proofs.Fibred

example : type_of% @Hyperbolic.exists_finite_covering_isFibredOverCircle := @Hyperbolic.exists_finite_covering_isFibredOverCircle_proved
#print axioms Hyperbolic.exists_finite_covering_isFibredOverCircle_proved
