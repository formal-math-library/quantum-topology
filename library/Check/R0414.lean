/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Casson.Statements
import Canon.Casson.Proofs.Additive

example : type_of% @Casson.invariant_additive_and_rokhlin := @Casson.invariant_additive_and_rokhlin_proved
#print axioms Casson.invariant_additive_and_rokhlin_proved
