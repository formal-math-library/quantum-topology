/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.DrinfeldDoubleProperties.Statements
import Canon.Hopf.DrinfeldDoubleProperties.Proofs

example : type_of% @Hopf.DrinfeldDouble.exists_braided_equivalence_center := @Hopf.DrinfeldDouble.exists_braided_equivalence_center_proved
#print axioms Hopf.DrinfeldDouble.exists_braided_equivalence_center_proved
