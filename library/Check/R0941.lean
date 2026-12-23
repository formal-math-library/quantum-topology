/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.Brieskorn.Statements
import Canon.Manifold3.Brieskorn.Proofs.Hikami

example : type_of% @Manifold3.hikami_brieskornHomologySphere := @Manifold3.hikami_brieskornHomologySphere_proved
#print axioms Manifold3.hikami_brieskornHomologySphere_proved
