/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Casson.Statements
import Canon.Casson.Proofs.Existence

example : type_of% @Casson.existsUnique_invariant := @Casson.existsUnique_invariant_proved
#print axioms Casson.existsUnique_invariant_proved
