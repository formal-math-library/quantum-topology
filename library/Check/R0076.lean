/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.CullerShalen.Statements
import Canon.Manifold3.CullerShalen.Proofs.BoundarySlope

example : type_of% @Manifold3.boundary_slope_of_isIdealPoint := @Manifold3.boundary_slope_of_isIdealPoint_proved
#print axioms Manifold3.boundary_slope_of_isIdealPoint_proved
