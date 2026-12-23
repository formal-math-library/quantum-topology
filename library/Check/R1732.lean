/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.LinearAdjunction.Statements
import Canon.InfinityCat.LinearAdjunction.Proofs

example : type_of% @InfinityCat.adjoints_linear_of_rigid := @InfinityCat.adjoints_linear_of_rigid_proved
#print axioms InfinityCat.adjoints_linear_of_rigid_proved
