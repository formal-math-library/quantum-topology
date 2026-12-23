/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.TQFT.Statements
import Canon.WRT.TQFT.Proofs

example : type_of% @WRT.exists_tqft := @WRT.exists_tqft_proved
#print axioms WRT.exists_tqft_proved
