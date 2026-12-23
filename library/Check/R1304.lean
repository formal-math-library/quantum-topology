/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoamCategories.SweepAround.Statements
import Canon.FoamCategories.SweepAround.Proofs

example : type_of% @FoamCat.sweepAround_isKhRMap_id := @FoamCat.sweepAround_isKhRMap_id_proved
#print axioms FoamCat.sweepAround_isKhRMap_id_proved
