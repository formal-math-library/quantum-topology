/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.QCoh.Statements
import Canon.DerivedGeometry.QCoh.Proofs

example : type_of% @DerivedGeometry.qcoh_is_limit_over_points := @DerivedGeometry.qcoh_is_limit_over_points_proved
#print axioms DerivedGeometry.qcoh_is_limit_over_points_proved
