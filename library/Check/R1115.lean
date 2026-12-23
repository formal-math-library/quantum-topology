/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.CartanRouquier.Statements
import Canon.Soergel.CartanRouquier.Proofs

example : type_of% @Soergel.rouquierCartan_faithful_simplyLaced := @Soergel.rouquierCartan_faithful_simplyLaced_proved
#print axioms Soergel.rouquierCartan_faithful_simplyLaced_proved
