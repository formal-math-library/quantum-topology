/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Asphericity.Statements
import Canon.Knot.Asphericity.Proofs

example : type_of% @Knot.isEilenbergMacLaneOne_complement := @Knot.isEilenbergMacLaneOne_complement_proved
#print axioms Knot.isEilenbergMacLaneOne_complement_proved
