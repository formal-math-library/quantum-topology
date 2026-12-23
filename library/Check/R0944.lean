/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CyclicSurgery.Statements
import Canon.Manifold3.CyclicSurgery.Proofs

example : type_of% @Manifold3.slopeDistance_le_one_of_isCyclic := @Manifold3.slopeDistance_le_one_of_isCyclic_proved
#print axioms Manifold3.slopeDistance_le_one_of_isCyclic_proved
