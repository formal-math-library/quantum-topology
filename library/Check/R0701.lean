/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.MoritaCentre.Statements
import Canon.TensorCat.MoritaCentre.Proofs.MoritaInvariance

example : type_of% @TensorCat.isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual := @TensorCat.isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual_proved
#print axioms TensorCat.isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual_proved
