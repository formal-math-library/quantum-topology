/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DrinfeldCategory.KohnoDrinfeld.Statements
import Canon.DrinfeldCategory.KohnoDrinfeld.Proofs

example : type_of% @kohno_drinfeld := @kohno_drinfeld_proved
#print axioms kohno_drinfeld_proved
