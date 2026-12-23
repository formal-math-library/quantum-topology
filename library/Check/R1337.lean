/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.SphereRecognition.Statements
import Canon.Manifold3.SphereRecognition.Proofs

example : type_of% @Manifold3.exists_algorithm_sphere_recognition := @Manifold3.exists_algorithm_sphere_recognition_proved
#print axioms Manifold3.exists_algorithm_sphere_recognition_proved
