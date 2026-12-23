/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MontesinosClassification.Statements
import Canon.Knot.MontesinosClassification.Proofs.Isotopic

example : type_of% @Knot.IsMontesinosLink.ambientIsotopic_of_invariants_eq := @Knot.IsMontesinosLink.ambientIsotopic_of_invariants_eq_proved
#print axioms Knot.IsMontesinosLink.ambientIsotopic_of_invariants_eq_proved
