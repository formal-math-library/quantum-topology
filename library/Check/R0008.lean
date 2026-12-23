/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.WordProblem.Statements
import Canon.Garside.WordProblem.Proofs

example : type_of% @Braid.word_problem_quadratic_time := @Braid.word_problem_quadratic_time_proved
#print axioms Braid.word_problem_quadratic_time_proved
