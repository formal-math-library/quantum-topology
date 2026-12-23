/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.DehnFillingCount.Statements
import Canon.Skein.DehnFillingCount.Proofs

example : type_of% @Skein.rank_skeinModule_fillings_eq_characterCount := @Skein.rank_skeinModule_fillings_eq_characterCount_proved
#print axioms Skein.rank_skeinModule_fillings_eq_characterCount_proved
