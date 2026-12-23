/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VolumeConjecture.KashaevExpansion.Statements
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SixCrossings

example : type_of% @VolumeConjecture.ohtsukiYokota_sixCrossings := @VolumeConjecture.ohtsukiYokota_sixCrossings_proved
#print axioms VolumeConjecture.ohtsukiYokota_sixCrossings_proved
