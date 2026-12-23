/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateIntegral.Statements
import Canon.StateIntegral.Proofs.Dilogarithm

example : type_of% @StateIntegral.faddeevPhi_rational := @StateIntegral.faddeevPhi_rational_proved
#print axioms StateIntegral.faddeevPhi_rational_proved
