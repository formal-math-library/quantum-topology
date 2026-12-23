/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.JonesValues.Statements
import Canon.LinkPoly.JonesValues.Proofs

example : type_of% @LinkPoly.eval_jones_one_and_cubeRoot := @LinkPoly.eval_jones_one_and_cubeRoot_proved
#print axioms LinkPoly.eval_jones_one_and_cubeRoot_proved
