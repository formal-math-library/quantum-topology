/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TopologicalHaken.Statements
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Decidable

example : type_of% @Manifold3.exists_algorithm_haken_homeomorphic := @Manifold3.exists_algorithm_haken_homeomorphic_proved
#print axioms Manifold3.exists_algorithm_haken_homeomorphic_proved
