/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteGauge.Amplitude.Statements
import Canon.FiniteGauge.Amplitude.Proofs

example : type_of% @FiniteGauge.dijkgraafWitten_isTQFT := @FiniteGauge.dijkgraafWitten_isTQFT_proved
#print axioms FiniteGauge.dijkgraafWitten_isTQFT_proved
