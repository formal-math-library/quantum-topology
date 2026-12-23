/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.SurfaceDefects.DomainWalls.Statements
import Canon.TensorCat.SurfaceDefects.DomainWalls.Proofs

example : type_of% @TensorCat.domainWalls_classified := @TensorCat.domainWalls_classified_proved
#print axioms TensorCat.domainWalls_classified_proved
