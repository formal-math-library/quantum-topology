/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KZ.DrinfeldKohno.Statements
import Canon.KZ.DrinfeldKohno.Proofs

example : type_of% @KZ.drinfeld_kohno := @KZ.drinfeld_kohno_proved
#print axioms KZ.drinfeld_kohno_proved
