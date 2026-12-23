/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.PolygonCode.Statements
import Canon.Knot.PolygonCode.Proofs

example : type_of% @Knot.PolygonCode.exists_computable_linkHomotopic := @Knot.PolygonCode.exists_computable_linkHomotopic_proved
#print axioms Knot.PolygonCode.exists_computable_linkHomotopic_proved
