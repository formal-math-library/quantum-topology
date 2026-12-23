/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.BlochInvariant.Statements
import Canon.Hyperbolic.BlochInvariant.Proofs

example : type_of% @Hyperbolic.blochInvariant_wellDefined := @Hyperbolic.blochInvariant_wellDefined_proved
#print axioms Hyperbolic.blochInvariant_wellDefined_proved
