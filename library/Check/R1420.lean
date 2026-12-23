/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.AndersenHansen.Statements
import Canon.VolumeConjecture.AndersenHansen.Proofs

example : type_of% @VolumeConjecture.andersenHansen_figureEight := @VolumeConjecture.andersenHansen_figureEight_proved
#print axioms VolumeConjecture.andersenHansen_figureEight_proved
