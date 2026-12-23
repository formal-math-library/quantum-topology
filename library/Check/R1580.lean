/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlaneCurve.HilbertSeries.Statements
import Canon.PlaneCurve.HilbertSeries.Proofs.HomflyNested

example : type_of% @PlaneCurve.homfly_eq_nestedHilbertSeries := @PlaneCurve.homfly_eq_nestedHilbertSeries_proved
#print axioms PlaneCurve.homfly_eq_nestedHilbertSeries_proved
