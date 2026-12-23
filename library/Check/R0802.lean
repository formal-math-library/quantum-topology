/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Yamada.Statements
import Canon.Braid.Yamada.Proofs

example : type_of% @Braid.exists_isClosure_numSeifertCircles := @Braid.exists_isClosure_numSeifertCircles_proved
#print axioms Braid.exists_isClosure_numSeifertCircles_proved
