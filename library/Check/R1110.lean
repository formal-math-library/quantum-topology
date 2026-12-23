/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.SpinTQFT.Statements
import Canon.WRT.SpinTQFT.Proofs

example : type_of% @WRT.exists_spin_tqft := @WRT.exists_spin_tqft_proved
#print axioms WRT.exists_spin_tqft_proved
