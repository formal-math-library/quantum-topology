/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.FiveTwo.Statements
import Canon.VolumeConjecture.FiveTwo.Proofs

example : type_of% @VolumeConjecture.volumeConjecture_fiveTwo := @VolumeConjecture.volumeConjecture_fiveTwo_proved
#print axioms VolumeConjecture.volumeConjecture_fiveTwo_proved
