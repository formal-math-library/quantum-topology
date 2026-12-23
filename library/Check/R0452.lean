/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FactorizationHomology.SurfaceExcision.Statements
import Canon.FactorizationHomology.SurfaceExcision.Proofs

example : type_of% @FactorizationHomology.surface_factorizationHomology_excision := @FactorizationHomology.surface_factorizationHomology_excision_proved
#print axioms FactorizationHomology.surface_factorizationHomology_excision_proved
