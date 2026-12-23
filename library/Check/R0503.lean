/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.Morse.Statements
import Canon.Bordism.Morse.Proofs

example : type_of% @BordismB.morseOperator_eq_and_exists_tqft := @BordismB.morseOperator_eq_and_exists_tqft_proved
#print axioms BordismB.morseOperator_eq_and_exists_tqft_proved
