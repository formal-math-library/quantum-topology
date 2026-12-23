/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ConformalNet.Duality.Statements
import Canon.ConformalNet.Duality.Proofs

example : type_of% @ConformalNet.Net.isFinite_of_isFullyDualizable := @ConformalNet.Net.isFinite_of_isFullyDualizable_proved
#print axioms ConformalNet.Net.isFinite_of_isFullyDualizable_proved
