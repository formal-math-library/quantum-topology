/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Casson.Statements
import Canon.Casson.Proofs.Reversal

example : type_of% @Casson.invariant_neg_orientation := @Casson.invariant_neg_orientation_proved
#print axioms Casson.invariant_neg_orientation_proved
