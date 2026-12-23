/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lescop.Invariant.Statements
import Canon.Lescop.Invariant.Proofs.Walker

example : type_of% @Lescop.lescopInvariant_eq_walker := @Lescop.lescopInvariant_eq_walker_proved
#print axioms Lescop.lescopInvariant_eq_walker_proved
