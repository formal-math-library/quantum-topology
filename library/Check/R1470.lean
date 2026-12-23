/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PlaneCurve.OblomkovShende.Statements
import Canon.PlaneCurve.OblomkovShende.Proofs

example : type_of% @PlaneCurve.oblomkovShende_maulik := @PlaneCurve.oblomkovShende_maulik_proved
#print axioms PlaneCurve.oblomkovShende_maulik_proved
