/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.SeifertEigenvalue.Statements
import Canon.ChernSimons.SeifertEigenvalue.Proofs

example : type_of% @ChernSimons.seifertTrivialContribution_eq_eigenvalueIntegral := @ChernSimons.seifertTrivialContribution_eq_eigenvalueIntegral_proved
#print axioms ChernSimons.seifertTrivialContribution_eq_eigenvalueIntegral_proved
