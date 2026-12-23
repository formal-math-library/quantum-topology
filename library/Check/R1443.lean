/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DefectTQFT.FRS.Correlator.Statements
import Canon.DefectTQFT.FRS.Correlator.Proofs

example : type_of% @DefectTQFT.FRS.existsUnique_correlator := @DefectTQFT.FRS.existsUnique_correlator_proved
#print axioms DefectTQFT.FRS.existsUnique_correlator_proved
