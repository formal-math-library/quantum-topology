/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.Unified.LMO.Statements
import Canon.WRT.Unified.LMO.Proofs

example : type_of% @WRT.isUnifiedInvariant_eq_of_lmo_eq := @WRT.isUnifiedInvariant_eq_of_lmo_eq_proved
#print axioms WRT.isUnifiedInvariant_eq_of_lmo_eq_proved
