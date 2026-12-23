/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.CrowellMurasugi.Statements
import Canon.Knot.CrowellMurasugi.Proofs

example : type_of% @Knot.isFibred_iff_isMonic_seifertAlexander_of_isAlternating := @Knot.isFibred_iff_isMonic_seifertAlexander_of_isAlternating_proved
#print axioms Knot.isFibred_iff_isMonic_seifertAlexander_of_isAlternating_proved
