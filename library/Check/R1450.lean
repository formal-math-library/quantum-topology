/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DefectTQFT.HQFT.Surgery.Statements
import Canon.DefectTQFT.HQFT.Surgery.Proofs

example : type_of% @DefectTQFT.exists_surgeryHQFT := @DefectTQFT.exists_surgeryHQFT_proved
#print axioms DefectTQFT.exists_surgeryHQFT_proved
