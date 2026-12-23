/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.PiecewiseLinear.Spine.Statements
import Canon.Topology.PiecewiseLinear.Spine.Proofs

example : type_of% @Matveev.exists_spineMoves := @Matveev.exists_spineMoves_proved
#print axioms Matveev.exists_spineMoves_proved
