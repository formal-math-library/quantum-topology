/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.BirmanExactSequence.Statements
import Canon.Surface.BirmanExactSequence.Proofs

example : type_of% @Surface.BirmanExactSequence.forget_surjective := @Surface.BirmanExactSequence.forget_surjective_proved
#print axioms Surface.BirmanExactSequence.forget_surjective_proved
