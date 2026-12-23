/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.IntegralLattice.Statements
import Canon.WRT.IntegralLattice.Proofs.LollipopBasis

example : type_of% @WRT.exists_lollipopBasis := @WRT.exists_lollipopBasis_proved
#print axioms WRT.exists_lollipopBasis_proved
