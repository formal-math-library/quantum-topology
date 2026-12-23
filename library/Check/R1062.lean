/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HomologyCylinder.Statements
import Canon.HomologyCylinder.Proofs.Massey

example : type_of% @HomologyCylinder.masseySet_nonempty_and_eq_of_johnsonHom_eq := @HomologyCylinder.masseySet_nonempty_and_eq_of_johnsonHom_eq_proved
#print axioms HomologyCylinder.masseySet_nonempty_and_eq_of_johnsonHom_eq_proved
