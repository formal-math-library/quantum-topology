/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HomologyCylinder.Statements
import Canon.HomologyCylinder.Proofs.JohnsonFiltration

example : type_of% @HomologyCylinder.exists_monoid_johnsonFiltration := @HomologyCylinder.exists_monoid_johnsonFiltration_proved
#print axioms HomologyCylinder.exists_monoid_johnsonFiltration_proved
