/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlaneCurve.WeightSeries.Statements
import Canon.PlaneCurve.WeightSeries.Proofs

example : type_of% @PlaneCurve.oblomkovShende_of_oblomkovRasmussenShende := @PlaneCurve.oblomkovShende_of_oblomkovRasmussenShende_proved
#print axioms PlaneCurve.oblomkovShende_of_oblomkovRasmussenShende_proved
