/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SurfaceKnot.StateSum.Statements
import Canon.SurfaceKnot.StateSum.Proofs

example : type_of% @SurfaceKnot.stateSum_invariant := @SurfaceKnot.stateSum_invariant_proved
#print axioms SurfaceKnot.stateSum_invariant_proved
