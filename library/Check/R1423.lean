/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.KashaevExpansion.Statements
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SevenCrossings

example : type_of% @VolumeConjecture.ohtsuki_sevenCrossings := @VolumeConjecture.ohtsuki_sevenCrossings_proved
#print axioms VolumeConjecture.ohtsuki_sevenCrossings_proved
