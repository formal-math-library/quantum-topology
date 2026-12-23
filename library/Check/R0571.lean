/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Verlinde.ChernSimons.Statements
import Canon.Verlinde.ChernSimons.Proofs

example : type_of% @Verlinde.exists_chernSimons_tqft := @Verlinde.exists_chernSimons_tqft_proved
#print axioms Verlinde.exists_chernSimons_tqft_proved
