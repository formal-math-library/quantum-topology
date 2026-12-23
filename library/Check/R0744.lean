/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.FiniteType.Filtrations.Statements
import Canon.Manifold3.FiniteType.Filtrations.Proofs.DegreeThreeYGraph

example : type_of% @Manifold3.asFiltration_three_mul_eq_yFiltration_two_mul := @Manifold3.asFiltration_three_mul_eq_yFiltration_two_mul_proved
#print axioms Manifold3.asFiltration_three_mul_eq_yFiltration_two_mul_proved
