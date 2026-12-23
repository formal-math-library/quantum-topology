/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.ConjugacyProblem.Statements
import Canon.Garside.ConjugacyProblem.Proofs

example : type_of% @Braid.conjugacy_problem_decidable := @Braid.conjugacy_problem_decidable_proved
#print axioms Braid.conjugacy_problem_decidable_proved
