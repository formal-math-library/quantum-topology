/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlaneCurve.NestedHilbert.Statements
import Canon.PlaneCurve.NestedHilbert.Proofs

example : type_of% @PlaneCurve.nestedPairs_projective_eulerCharacteristic := @PlaneCurve.nestedPairs_projective_eulerCharacteristic_proved
#print axioms PlaneCurve.nestedPairs_projective_eulerCharacteristic_proved
