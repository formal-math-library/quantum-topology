/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherTheorems.CassonCore.Statements
import Canon.FurtherTheorems.CassonCore.Proofs.RationalGenerator

example : type_of% @FurtherTheorems.CassonCore.rationalGenerator := @FurtherTheorems.CassonCore.rationalGenerator_proved
#print axioms FurtherTheorems.CassonCore.rationalGenerator_proved
