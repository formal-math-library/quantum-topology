/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ToricCode.Statements
import Canon.ToricCode.Proofs

example : type_of% @ToricCode.toricCode_errorCorrecting := @ToricCode.toricCode_errorCorrecting_proved
#print axioms ToricCode.toricCode_errorCorrecting_proved
