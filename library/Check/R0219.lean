/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.OcneanuRigidity.Statements
import Canon.TensorCat.OcneanuRigidity.Proofs

example : type_of% @TensorCat.ocneanu_rigidity_basedRing := @TensorCat.ocneanu_rigidity_basedRing_proved
#print axioms TensorCat.ocneanu_rigidity_basedRing_proved
