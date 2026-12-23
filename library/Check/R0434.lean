/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.WhiteheadDouble.Statements
import Canon.VolumeConjecture.WhiteheadDouble.Proofs

example : type_of% @VolumeConjecture.volumeConjecture_whiteheadDouble := @VolumeConjecture.volumeConjecture_whiteheadDouble_proved
#print axioms VolumeConjecture.volumeConjecture_whiteheadDouble_proved
