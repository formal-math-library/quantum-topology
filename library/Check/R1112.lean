/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ReshetikhinTuraev.Refined.Statements
import Canon.ReshetikhinTuraev.Refined.Proofs.Cohomological

example : type_of% @ReshetikhinTuraev.cohomological_refinement := @ReshetikhinTuraev.cohomological_refinement_proved
#print axioms ReshetikhinTuraev.cohomological_refinement_proved
