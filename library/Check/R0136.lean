/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.NormalSurface.SpanningDisc.Statements
import Canon.NormalSurface.SpanningDisc.Proofs

example : type_of% @NormalSurface.exists_vertex_spanning_disc_and_polynomial_triangulation := @NormalSurface.exists_vertex_spanning_disc_and_polynomial_triangulation_proved
#print axioms NormalSurface.exists_vertex_spanning_disc_and_polynomial_triangulation_proved
