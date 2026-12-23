/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ConformalNet.Dual.Statements
import Canon.ConformalNet.Dual.Proofs

example : type_of% @ConformalNet.Net.isFullyDualizable_of_isFinite := @ConformalNet.Net.isFullyDualizable_of_isFinite_proved
#print axioms ConformalNet.Net.isFullyDualizable_of_isFinite_proved
