/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.Foamation.Statements
import Canon.FoamCategories.Foamation.Proofs

example : type_of% @FoamCat.exists_foamation := @FoamCat.exists_foamation_proved
#print axioms FoamCat.exists_foamation_proved
