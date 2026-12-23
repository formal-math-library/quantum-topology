/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.TorusKnot.Statements
import Canon.VolumeConjecture.TorusKnot.Proofs

example : type_of% @VolumeConjecture.volumeConjecture_torusKnot := @VolumeConjecture.volumeConjecture_torusKnot_proved
#print axioms VolumeConjecture.volumeConjecture_torusKnot_proved
