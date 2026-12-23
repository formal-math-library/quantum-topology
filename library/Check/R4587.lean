/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.TameLink.Statements
import Canon.FurtherNotions.TameLink.Proofs

example : type_of% @ComparisonTheorems.TameLink.isTameLink_iff_isPLLink := @ComparisonTheorems.TameLink.isTameLink_iff_isPLLink_proved
#print axioms ComparisonTheorems.TameLink.isTameLink_iff_isPLLink_proved
