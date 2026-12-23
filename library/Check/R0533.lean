/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.ConformalBlocks.Statements
import Canon.WRT.ConformalBlocks.Proofs

example : type_of% @WRT.exists_conformalBlocksBasis := @WRT.exists_conformalBlocksBasis_proved
#print axioms WRT.exists_conformalBlocksBasis_proved
