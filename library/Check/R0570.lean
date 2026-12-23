/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Statements
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs

example : type_of% @ReshetikhinTuraev.exists_extended_theory := @ReshetikhinTuraev.exists_extended_theory_proved
#print axioms ReshetikhinTuraev.exists_extended_theory_proved
