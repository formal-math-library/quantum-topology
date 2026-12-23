/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InstantonFloer.ReducedSpectralSequence.Statements
import Canon.InstantonFloer.ReducedSpectralSequence.Proofs

example : type_of% @SingularInstanton.exists_spectralSequence_reducedKhovanov_reducedHomology := @SingularInstanton.exists_spectralSequence_reducedKhovanov_reducedHomology_proved
#print axioms SingularInstanton.exists_spectralSequence_reducedKhovanov_reducedHomology_proved
