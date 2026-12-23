/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.FiniteType.Filtrations.Statements
import Canon.Manifold3.FiniteType.Filtrations.Proofs.OddSteps

example : type_of% @Manifold3.yFiltration_two_mul_add_one_eq := @Manifold3.yFiltration_two_mul_add_one_eq_proved
#print axioms Manifold3.yFiltration_two_mul_add_one_eq_proved
