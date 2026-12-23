/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.MortonFranksWilliams.Statements
import Canon.Homfly.MortonFranksWilliams.Proofs

example : type_of% @Homfly.mfw_sharp_fullTwist := @Homfly.mfw_sharp_fullTwist_proved
#print axioms Homfly.mfw_sharp_fullTwist_proved
