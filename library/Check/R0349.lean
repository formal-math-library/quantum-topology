/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.BranchedCover.Statements
import Canon.HeegaardFloer.BranchedCover.Proofs.RankBounds

example : type_of% @HeegaardFloer.determinant_le_finrank_isHatHomology_le_finrank_reducedHomology := @HeegaardFloer.determinant_le_finrank_isHatHomology_le_finrank_reducedHomology_proved
#print axioms HeegaardFloer.determinant_le_finrank_isHatHomology_le_finrank_reducedHomology_proved
