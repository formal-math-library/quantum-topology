/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KazhdanWenzl.Determination.Statements
import Canon.KazhdanWenzl.Determination.Proofs

example : type_of% @TubaWenzl.braiding_eigenvalues_determine := @TubaWenzl.braiding_eigenvalues_determine_proved
#print axioms TubaWenzl.braiding_eigenvalues_determine_proved
