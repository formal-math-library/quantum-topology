/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.KnotCorrectedSeries.Statements
import Canon.Jacobi.KnotCorrectedSeries.Proofs.Convergence

example : type_of% @Jacobi.integrableOn_knotConfigurationDensity := @Jacobi.integrableOn_knotConfigurationDensity_proved
#print axioms Jacobi.integrableOn_knotConfigurationDensity_proved
