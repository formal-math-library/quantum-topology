/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lescop.Invariant.Statements
import Canon.Lescop.Invariant.Proofs.Alexander

example : type_of% @Lescop.lescopInvariant_eq_of_cohomologyRing_alexander := @Lescop.lescopInvariant_eq_of_cohomologyRing_alexander_proved
#print axioms Lescop.lescopInvariant_eq_of_cohomologyRing_alexander_proved
