/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HigherCat.Morita.Statements
import Canon.HigherCat.Morita.Proofs

example : type_of% @HigherCat.exists_isMoritaCategory := @HigherCat.exists_isMoritaCategory_proved
#print axioms HigherCat.exists_isMoritaCategory_proved
