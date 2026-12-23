/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.Mutation.Statements
import Canon.LinkPoly.Mutation.Proofs.Satellite

example : type_of% @LinkPoly.jones_satellite_eq_of_isMutant := @LinkPoly.jones_satellite_eq_of_isMutant_proved
#print axioms LinkPoly.jones_satellite_eq_of_isMutant_proved
