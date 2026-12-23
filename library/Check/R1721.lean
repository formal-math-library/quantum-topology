/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.PropertyP.Statements
import Canon.DehnSurgery.PropertyP.Proofs.UnitSurgeries

example : type_of% @DehnSurgery.exists_su2_nonabelian_of_unit := @DehnSurgery.exists_su2_nonabelian_of_unit_proved
#print axioms DehnSurgery.exists_su2_nonabelian_of_unit_proved
