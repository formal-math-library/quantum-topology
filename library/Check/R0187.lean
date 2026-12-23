/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tangle.KauffmanBracket.Statements
import Canon.Tangle.KauffmanBracket.Proofs

example : type_of% @TangleB.PD.normalizedBracket_eq_of_isotopic := @TangleB.PD.normalizedBracket_eq_of_isotopic_proved
#print axioms TangleB.PD.normalizedBracket_eq_of_isotopic_proved
