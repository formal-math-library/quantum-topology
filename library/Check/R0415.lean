/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Casson.Heegaard.Statements
import Canon.Casson.Heegaard.Proofs

example : type_of% @Casson.heegaard_formula := @Casson.heegaard_formula_proved
#print axioms Casson.heegaard_formula_proved
