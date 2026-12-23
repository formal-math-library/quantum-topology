/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.GraphBasis.Statements
import Canon.Homfly.GraphBasis.Proofs

example : type_of% @Homfly.sunSkein_graphBasis := @Homfly.sunSkein_graphBasis_proved
#print axioms Homfly.sunSkein_graphBasis_proved
