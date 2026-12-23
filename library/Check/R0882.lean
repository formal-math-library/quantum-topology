/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Quandle.Statements
import Canon.Knot.Quandle.Proofs

example : type_of% @Knot.homeomorphEquivalent_or_reversedMirror_iff := @Knot.homeomorphEquivalent_or_reversedMirror_iff_proved
#print axioms Knot.homeomorphEquivalent_or_reversedMirror_iff_proved
