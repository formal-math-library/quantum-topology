/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusKnotSurgery.Statements
import Canon.Manifold3.TorusKnotSurgery.Proofs.ConnectedSum

example : type_of% @Manifold3.torusKnot_surgery_isConnectedSum := @Manifold3.torusKnot_surgery_isConnectedSum_proved
#print axioms Manifold3.torusKnot_surgery_isConnectedSum_proved
