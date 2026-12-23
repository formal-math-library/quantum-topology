/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.Statements
import Canon.QuantumInvariant.Proofs.UnifiedInvariant

example : type_of% @WRT.Lie.existsUnique_eval_eq_of_isValueAt := @WRT.Lie.existsUnique_eval_eq_of_isValueAt_proved
#print axioms WRT.Lie.existsUnique_eval_eq_of_isValueAt_proved
