/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.PropertyP.Statements
import Canon.DehnSurgery.PropertyP.Proofs.SmallSurgeries

example : type_of% @DehnSurgery.exists_su2_nonabelian_of_abs_le_two := @DehnSurgery.exists_su2_nonabelian_of_abs_le_two_proved
#print axioms DehnSurgery.exists_su2_nonabelian_of_abs_le_two_proved
