/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.MortonFranksWilliams.Statements
import Canon.Homfly.MortonFranksWilliams.Proofs

example : type_of% @Homfly.mfw_lowestVDegree := @Homfly.mfw_lowestVDegree_proved
#print axioms Homfly.mfw_lowestVDegree_proved
