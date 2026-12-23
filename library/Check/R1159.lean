/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.SUNReduced.Statements
import Canon.Homfly.SUNReduced.Proofs

example : type_of% @Homfly.sunSkein_reduced := @Homfly.sunSkein_reduced_proved
#print axioms Homfly.sunSkein_reduced_proved
