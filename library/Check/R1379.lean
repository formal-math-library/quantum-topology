/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Transverse.Statements
import Canon.Knot.Transverse.Proofs

example : type_of% @Knot.Link.exists_transverselyIsotopic_isClosedBraidAboutAxis := @Knot.Link.exists_transverselyIsotopic_isClosedBraidAboutAxis_proved
#print axioms Knot.Link.exists_transverselyIsotopic_isClosedBraidAboutAxis_proved
