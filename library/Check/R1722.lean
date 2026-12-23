/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.PropertyP.Statements
import Canon.DehnSurgery.PropertyP.Proofs

example : type_of% @DehnSurgery.propertyP := @DehnSurgery.propertyP_proved
#print axioms DehnSurgery.propertyP_proved
