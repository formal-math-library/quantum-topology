/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.CartanRouquier.Statements
import Canon.Soergel.CartanRouquier.Proofs

example : type_of% @Soergel.rouquierCartanCentred_faithful := @Soergel.rouquierCartanCentred_faithful_proved
#print axioms Soergel.rouquierCartanCentred_faithful_proved
