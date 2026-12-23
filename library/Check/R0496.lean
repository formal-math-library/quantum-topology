/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CGP.RenormalizedInvariant.Statements
import Canon.CGP.RenormalizedInvariant.Proofs

example : type_of% @CGP.renormalized_wellDefined := @CGP.renormalized_wellDefined_proved
#print axioms CGP.renormalized_wellDefined_proved
