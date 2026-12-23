/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.HomCount.Statements
import Canon.Knot.HomCount.Proofs

example : type_of% @Knot.homCount_perm_three_and_dihedralGroup_five := @Knot.homCount_perm_three_and_dihedralGroup_five_proved
#print axioms Knot.homCount_perm_three_and_dihedralGroup_five_proved
