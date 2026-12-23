/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InstantonFloer.CubeSpectralSequence.Statements
import Canon.InstantonFloer.CubeSpectralSequence.Proofs

example : type_of% @SingularInstanton.exists_spectralSequence_khovanov_unreducedHomology := @SingularInstanton.exists_spectralSequence_khovanov_unreducedHomology_proved
#print axioms SingularInstanton.exists_spectralSequence_khovanov_unreducedHomology_proved
