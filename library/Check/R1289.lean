/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Statements
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs

example : type_of% @FoamCat.KirbyColour.kirbyColouredKhR_eq_skeinModule := @FoamCat.KirbyColour.kirbyColouredKhR_eq_skeinModule_proved
#print axioms FoamCat.KirbyColour.kirbyColouredKhR_eq_skeinModule_proved
