/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.BirmanExactSequence.Statements
import Canon.Surface.BirmanExactSequence.Proofs

example : type_of% @Surface.BirmanExactSequence.exists_pushHom := @Surface.BirmanExactSequence.exists_pushHom_proved
#print axioms Surface.BirmanExactSequence.exists_pushHom_proved
