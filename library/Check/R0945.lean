/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CyclicSurgery.Statements
import Canon.Manifold3.CyclicSurgery.Proofs.ThreeSlopes

example : type_of% @Manifold3.exists_eq_or_eq_neg_of_four_isCyclic := @Manifold3.exists_eq_or_eq_neg_of_four_isCyclic_proved
#print axioms Manifold3.exists_eq_or_eq_neg_of_four_isCyclic_proved
