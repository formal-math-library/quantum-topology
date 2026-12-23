/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MontesinosClassification.Statements
import Canon.Knot.MontesinosClassification.Proofs

example : type_of% @Knot.IsMontesinosLink.invariants_eq_of_equivalent := @Knot.IsMontesinosLink.invariants_eq_of_equivalent_proved
#print axioms Knot.IsMontesinosLink.invariants_eq_of_equivalent_proved
