/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CyclicExpansion.Statements
import Canon.CyclicExpansion.Proofs.SurfaceGroupAMU

example : type_of% @QuantumRep.amu_surface_group_of_isLinkPolynomial := @QuantumRep.amu_surface_group_of_isLinkPolynomial_proved
#print axioms QuantumRep.amu_surface_group_of_isLinkPolynomial_proved
