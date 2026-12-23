/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Hyperbolic.VirtualProperties.Proofs

example : type_of% @Hyperbolic.exists_finite_covering_isHaken := @Hyperbolic.exists_finite_covering_isHaken_proved
#print axioms Hyperbolic.exists_finite_covering_isHaken_proved
