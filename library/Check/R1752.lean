/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.DeRham.Statements
import Canon.DerivedGeometry.DeRham.Proofs

example : type_of% @DerivedGeometry.deRham_sees_reducedPoints := @DerivedGeometry.deRham_sees_reducedPoints_proved
#print axioms DerivedGeometry.deRham_sees_reducedPoints_proved
