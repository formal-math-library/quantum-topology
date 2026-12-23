/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DGGPR.Statements
import Canon.DGGPR.Proofs

example : type_of% @DGGPR.exists_admissibleTQFT := @DGGPR.exists_admissibleTQFT_proved
#print axioms DGGPR.exists_admissibleTQFT_proved
