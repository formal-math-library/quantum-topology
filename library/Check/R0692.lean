/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BMW.TangleAlgebra.Statements
import Canon.BMW.TangleAlgebra.Proofs

example : type_of% @BWMAlgebra.mortonWassermann_bijective := @BWMAlgebra.mortonWassermann_bijective_proved
#print axioms BWMAlgebra.mortonWassermann_bijective_proved
