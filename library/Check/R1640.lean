/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.ConormalTorus.Statements
import Canon.Knot.ConormalTorus.Proofs

example : type_of% @Knot.legendrianIsotopic_unitConormalTorus := @Knot.legendrianIsotopic_unitConormalTorus_proved
#print axioms Knot.legendrianIsotopic_unitConormalTorus_proved
