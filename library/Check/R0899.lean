/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusKnotSurgery.Statements
import Canon.Manifold3.TorusKnotSurgery.Proofs

example : type_of% @Manifold3.exists_seifertFibration_torusKnot_surgery := @Manifold3.exists_seifertFibration_torusKnot_surgery_proved
#print axioms Manifold3.exists_seifertFibration_torusKnot_surgery_proved
