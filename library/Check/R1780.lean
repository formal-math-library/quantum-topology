/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.FlatDescent.Statements
import Canon.DerivedGeometry.FlatDescent.Proofs

example : type_of% @DerivedGeometry.modules_satisfy_flatDescent := @DerivedGeometry.modules_satisfy_flatDescent_proved
#print axioms DerivedGeometry.modules_satisfy_flatDescent_proved
