/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.Ball.Statements
import Canon.FoamCategories.Ball.Proofs

example : type_of% @FoamCat.exists_functor_ballCat := @FoamCat.exists_functor_ballCat_proved
#print axioms FoamCat.exists_functor_ballCat_proved
