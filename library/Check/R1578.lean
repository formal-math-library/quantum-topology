/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlaneCurve.HilbertSeries.Statements
import Canon.PlaneCurve.HilbertSeries.Proofs.UnreducedSeries

example : type_of% @PlaneCurve.unreducedSeries_eq_hilbertSeries := @PlaneCurve.unreducedSeries_eq_hilbertSeries_proved
#print axioms PlaneCurve.unreducedSeries_eq_hilbertSeries_proved
