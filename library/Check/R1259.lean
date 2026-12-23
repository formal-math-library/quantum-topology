/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.FoamComplex.Statements
import Canon.FoamCategories.FoamComplex.Proofs

example : type_of% @FoamCat.foamComplex_invariance := @FoamCat.foamComplex_invariance_proved
#print axioms FoamCat.foamComplex_invariance_proved
