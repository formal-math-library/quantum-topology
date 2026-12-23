/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DefectTQFT.FRS.Factorisation.Statements
import Canon.DefectTQFT.FRS.Factorisation.Proofs

example : type_of% @DefectTQFT.FRS.factorisation_correlator := @DefectTQFT.FRS.factorisation_correlator_proved
#print axioms DefectTQFT.FRS.factorisation_correlator_proved
