/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.DiscStringLink.Statements
import Canon.Knot.DiscStringLink.Proofs

example : type_of% @DiscStringLink.exists_group_homotopyClass := @DiscStringLink.exists_group_homotopyClass_proved
#print axioms DiscStringLink.exists_group_homotopyClass_proved
