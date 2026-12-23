/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Peripheral.Statements
import Canon.Knot.Peripheral.Proofs

example : type_of% @Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral := @Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved
#print axioms Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved
