/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ToricCode.RandomBond.Statements
import Canon.ToricCode.RandomBond.Proofs

example : type_of% @ToricCode.optimalThreshold_eq_nishimoriCriticalPoint := @ToricCode.optimalThreshold_eq_nishimoriCriticalPoint_proved
#print axioms ToricCode.optimalThreshold_eq_nishimoriCriticalPoint_proved
