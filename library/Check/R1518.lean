/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Statements
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Proofs

example : type_of% @FockGoncharov.hitchinRep_isBorelAnosov := @FockGoncharov.hitchinRep_isBorelAnosov_proved
#print axioms FockGoncharov.hitchinRep_isBorelAnosov_proved
