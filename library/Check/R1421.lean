/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.KashaevExpansion.Statements
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo

example : type_of% @VolumeConjecture.ohtsuki_fiveTwo := @VolumeConjecture.ohtsuki_fiveTwo_proved
#print axioms VolumeConjecture.ohtsuki_fiveTwo_proved
