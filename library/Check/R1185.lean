/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GPPV.Statements
import Canon.GPPV.Proofs.Invariance

example : type_of% @Plumbing.Graph.zhatCoeff_eq_of_isBlowUp := @Plumbing.Graph.zhatCoeff_eq_of_isBlowUp_proved
#print axioms Plumbing.Graph.zhatCoeff_eq_of_isBlowUp_proved
