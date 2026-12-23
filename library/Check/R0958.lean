/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.MortonCromwell.Statements
import Canon.LinkPoly.MortonCromwell.Proofs

example : type_of% @LinkPoly.homfly_threeParallel_ne := @LinkPoly.homfly_threeParallel_ne_proved
#print axioms LinkPoly.homfly_threeParallel_ne_proved
