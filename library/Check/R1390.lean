/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Legendrian.Statements
import Canon.Knot.Legendrian.Proofs

example : type_of% @Knot.Link.isThurstonBennequinNumber_le_khovanovCohomology := @Knot.Link.isThurstonBennequinNumber_le_khovanovCohomology_proved
#print axioms Knot.Link.isThurstonBennequinNumber_le_khovanovCohomology_proved
