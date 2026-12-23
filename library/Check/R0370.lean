/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.Webster.Statements
import Canon.FoamCategories.Webster.Proofs

example : type_of% @FoamCat.Webster.webster_categorification := @FoamCat.Webster.webster_categorification_proved
#print axioms FoamCat.Webster.webster_categorification_proved
