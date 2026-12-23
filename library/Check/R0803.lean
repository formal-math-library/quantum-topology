/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Yamada.Statements
import Canon.Braid.Yamada.Proofs

example : type_of% @Braid.isLeast_numSeifertCircles_braidIndex := @Braid.isLeast_numSeifertCircles_braidIndex_proved
#print axioms Braid.isLeast_numSeifertCircles_braidIndex_proved
