/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.Verlinde.Statements
import Canon.TensorCat.Verlinde.Proofs

example : type_of% @TensorCat.verlinde_formula_premodular := @TensorCat.verlinde_formula_premodular_proved
#print axioms TensorCat.verlinde_formula_premodular_proved
