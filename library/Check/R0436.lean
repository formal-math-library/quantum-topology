/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.SixOne.Statements
import Canon.VolumeConjecture.SixOne.Proofs

example : type_of% @VolumeConjecture.volumeConjecture_sixOne := @VolumeConjecture.volumeConjecture_sixOne_proved
#print axioms VolumeConjecture.volumeConjecture_sixOne_proved
