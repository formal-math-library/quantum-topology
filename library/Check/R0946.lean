/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CyclicSurgery.Statements
import Canon.Manifold3.CyclicSurgery.Proofs.Integrality

example : type_of% @Knot.eq_one_or_eq_neg_one_of_isCyclic_surgery := @Knot.eq_one_or_eq_neg_one_of_isCyclic_surgery_proved
#print axioms Knot.eq_one_or_eq_neg_one_of_isCyclic_surgery_proved
