/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BorderedFloer.ImmersedCurve.Statements
import Canon.BorderedFloer.ImmersedCurve.Proofs.CurveInvariant

example : type_of% @BorderedFloer.exists_immersedCurveInvariant := @BorderedFloer.exists_immersedCurveInvariant_proved
#print axioms BorderedFloer.exists_immersedCurveInvariant_proved
