/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.BurnsideFunctor.Statements
import Canon.Khovanov.BurnsideFunctor.Proofs

example : type_of% @KhovanovB.exists_burnsideFunctor_and_spatialRefinement := @KhovanovB.exists_burnsideFunctor_and_spatialRefinement_proved
#print axioms KhovanovB.exists_burnsideFunctor_and_spatialRefinement_proved
