/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.GreedyNormalForm.Statements
import Canon.Garside.GreedyNormalForm.Proofs

example : type_of% @Braid.existsUnique_greedy_normal_form := @Braid.existsUnique_greedy_normal_form_proved
#print axioms Braid.existsUnique_greedy_normal_form_proved
