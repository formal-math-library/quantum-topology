/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Geometry.Conifold.SolidTorus.Statements
import Canon.Geometry.Conifold.SolidTorus.Proofs

example : type_of% @ConifoldTransition.exists_knotLagrangian := @ConifoldTransition.exists_knotLagrangian_proved
#print axioms ConifoldTransition.exists_knotLagrangian_proved
