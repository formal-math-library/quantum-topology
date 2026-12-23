/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lyubashenko.RenormalizedInvariant.Statements
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

example : type_of% @Lyubashenko.renormalized_invariant := @Lyubashenko.renormalized_invariant_proved
#print axioms Lyubashenko.renormalized_invariant_proved
