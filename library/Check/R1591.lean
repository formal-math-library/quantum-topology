/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.ConjugacyProblem.Statements
import Canon.Surface.ConjugacyProblem.Proofs

example : type_of% @Surface.exists_algorithm_isConj_mappingClass := @Surface.exists_algorithm_isConj_mappingClass_proved
#print axioms Surface.exists_algorithm_isConj_mappingClass_proved
