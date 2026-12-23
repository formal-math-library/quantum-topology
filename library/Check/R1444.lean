/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DefectTQFT.FRS.MappingClassInvariance.Statements
import Canon.DefectTQFT.FRS.MappingClassInvariance.Proofs

example : type_of% @DefectTQFT.FRS.correlator_map_eq := @DefectTQFT.FRS.correlator_map_eq_proved
#print axioms DefectTQFT.FRS.correlator_map_eq_proved
