/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.Kirby.BandSum.Statements
import Canon.FoamCategories.Kirby.BandSum.Proofs

example : type_of% @FoamCat.exists_kirbyColour := @FoamCat.exists_kirbyColour_proved
#print axioms FoamCat.exists_kirbyColour_proved
