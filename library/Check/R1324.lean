/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DefectTQFT.Gray.Statements
import Canon.DefectTQFT.Gray.Proofs

example : type_of% @DefectTQFT.tPrime_isLinearGrayCategory := @DefectTQFT.tPrime_isLinearGrayCategory_proved
#print axioms DefectTQFT.tPrime_isLinearGrayCategory_proved
