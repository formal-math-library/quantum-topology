/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.IntegralLattice.Statements
import Canon.WRT.IntegralLattice.Proofs.FiniteFieldRepresentation

example : type_of% @WRT.exists_finiteFieldRepresentation := @WRT.exists_finiteFieldRepresentation_proved
#print axioms WRT.exists_finiteFieldRepresentation_proved
