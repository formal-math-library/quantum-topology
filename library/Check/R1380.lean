/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Transverse.Statements
import Canon.Knot.Transverse.Proofs

example : type_of% @Knot.Link.transverselyIsotopic_iff_positiveMarkovEquiv := @Knot.Link.transverselyIsotopic_iff_positiveMarkovEquiv_proved
#print axioms Knot.Link.transverselyIsotopic_iff_positiveMarkovEquiv_proved
