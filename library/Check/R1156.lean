/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.SUNSkein.Statements
import Canon.Homfly.SUNSkein.Proofs

example : type_of% @Homfly.sunSkeinCategory_modular := @Homfly.sunSkeinCategory_modular_proved
#print axioms Homfly.sunSkeinCategory_modular_proved
