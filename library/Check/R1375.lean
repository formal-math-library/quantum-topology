/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.JohnsonHomomorphism.Statements
import Canon.Surface.JohnsonHomomorphism.Proofs.FiniteGenerationTheorem

example : type_of% @Surface.exists_boundingPairMaps_closure_eq_torelliGroup := @Surface.exists_boundingPairMaps_closure_eq_torelliGroup_proved
#print axioms Surface.exists_boundingPairMaps_closure_eq_torelliGroup_proved
