/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.JonesValues.Statements
import Canon.LinkPoly.JonesValues.Proofs

example : type_of% @LinkPoly.deriv_jones_one := @LinkPoly.deriv_jones_one_proved
#print axioms LinkPoly.deriv_jones_one_proved
