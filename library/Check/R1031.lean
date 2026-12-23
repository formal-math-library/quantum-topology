/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.IntegralTreePart.Statements
import Canon.Kontsevich.IntegralTreePart.Proofs.LogTreePart

example : type_of% @Kontsevich.treeReduction_log_eq_zero_iff := @Kontsevich.treeReduction_log_eq_zero_iff_proved
#print axioms Kontsevich.treeReduction_log_eq_zero_iff_proved
