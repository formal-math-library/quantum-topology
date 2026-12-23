/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Dehornoy.Statements
import Canon.Braid.Dehornoy.Proofs.WordProblem

example : type_of% @Braid.BraidGroup.dehornoy_word_problem := @Braid.BraidGroup.dehornoy_word_problem_proved
#print axioms Braid.BraidGroup.dehornoy_word_problem_proved
