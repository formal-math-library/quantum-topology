/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateSum.Invariant.Statements
import Canon.StateSum.Invariant.Proofs

example : type_of% @StateSum.isPLInvariant_invariant := @StateSum.isPLInvariant_invariant_proved
#print axioms StateSum.isPLInvariant_invariant_proved
