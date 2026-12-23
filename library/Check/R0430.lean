/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.Kashaev.Statements
import Canon.VolumeConjecture.Kashaev.Proofs

example : type_of% @VolumeConjecture.volumeConjecture_of_kashaev := @VolumeConjecture.volumeConjecture_of_kashaev_proved
#print axioms VolumeConjecture.volumeConjecture_of_kashaev_proved
