/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.BirmanExactSequence.Statements
import Canon.Surface.BirmanExactSequence.Proofs

example : type_of% @Surface.BirmanExactSequence.push_injective := @Surface.BirmanExactSequence.push_injective_proved
#print axioms Surface.BirmanExactSequence.push_injective_proved
