/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.WittTheorems.Statements
import Canon.TensorCat.WittTheorems.Proofs

example : type_of% @TensorCat.superWittKernel_isCyclic_card_sixteen := @TensorCat.superWittKernel_isCyclic_card_sixteen_proved
#print axioms TensorCat.superWittKernel_isCyclic_card_sixteen_proved
