/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.HigherCentralCharge.Statements
import Canon.TensorCat.HigherCentralCharge.Proofs.ClassGroup

example : type_of% @TensorCat.wittClasses_commGroup := @TensorCat.wittClasses_commGroup_proved
#print axioms TensorCat.wittClasses_commGroup_proved
