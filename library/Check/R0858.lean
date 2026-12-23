/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.DrinfeldDoubleProperties.Statements
import Canon.Hopf.DrinfeldDoubleProperties.Proofs

example : type_of% @Hopf.DrinfeldDouble.isFactorizable_and_bijective := @Hopf.DrinfeldDouble.isFactorizable_and_bijective_proved
#print axioms Hopf.DrinfeldDouble.isFactorizable_and_bijective_proved
