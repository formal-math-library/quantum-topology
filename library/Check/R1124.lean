/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.LarsenWang.Statements
import Canon.WRT.LarsenWang.Proofs

example : type_of% @WRT.closure_norm_so3Invariant := @WRT.closure_norm_so3Invariant_proved
#print axioms WRT.closure_norm_so3Invariant_proved
