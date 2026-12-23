/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ClassicalLanglands.Representation.HighestWeight.Statements
import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs

example : type_of% @representationsOfReductiveGroups := @representationsOfReductiveGroups_proved
#print axioms representationsOfReductiveGroups_proved
