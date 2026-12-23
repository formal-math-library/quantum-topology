/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.RefinedBlochInvariant.Statements
import Canon.Hyperbolic.RefinedBlochInvariant.Proofs

example : type_of% @Hyperbolic.refinedBlochInvariant_wellDefined := @Hyperbolic.refinedBlochInvariant_wellDefined_proved
#print axioms Hyperbolic.refinedBlochInvariant_wellDefined_proved
