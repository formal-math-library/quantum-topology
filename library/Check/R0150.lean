/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.Higher.FieldTheory.Statements
import Canon.Bordism.Higher.FieldTheory.Proofs

example : type_of% @HigherBord.exists_isBordismComparison_braided := @HigherBord.exists_isBordismComparison_braided_proved
#print axioms HigherBord.exists_isBordismComparison_braided_proved
