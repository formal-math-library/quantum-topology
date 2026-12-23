/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.Statements
import Canon.WRT.Proofs

example : type_of% @WRT.isLinkValue_eq_of_kirbyEquivalent := @WRT.isLinkValue_eq_of_kirbyEquivalent_proved
#print axioms WRT.isLinkValue_eq_of_kirbyEquivalent_proved
