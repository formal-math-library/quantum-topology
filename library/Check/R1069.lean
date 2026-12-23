/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateIntegral.Statements
import Canon.StateIntegral.Proofs.FigureEight

example : type_of% @StateIntegral.dilogRatioIntegral_rational := @StateIntegral.dilogRatioIntegral_rational_proved
#print axioms StateIntegral.dilogRatioIntegral_rational_proved
