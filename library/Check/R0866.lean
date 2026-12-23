/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.MortonFranksWilliams.Statements
import Canon.Homfly.MortonFranksWilliams.Proofs

example : type_of% @Homfly.mfw_braidIndex := @Homfly.mfw_braidIndex_proved
#print axioms Homfly.mfw_braidIndex_proved
