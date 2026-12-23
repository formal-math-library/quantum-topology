/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Graph.TutteComplexity.Statements
import Canon.Graph.TutteComplexity.Proofs

example : type_of% @Graph.tutte_evaluation_dichotomy := @Graph.tutte_evaluation_dichotomy_proved
#print axioms Graph.tutte_evaluation_dichotomy_proved
