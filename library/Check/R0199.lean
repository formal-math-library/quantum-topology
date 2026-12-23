/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.EvenPart.Statements
import Canon.Subfactor.EvenPart.Proofs

example : type_of% @Subfactor.evenPart_haagerup_exotic := @Subfactor.evenPart_haagerup_exotic_proved
#print axioms Subfactor.evenPart_haagerup_exotic_proved
