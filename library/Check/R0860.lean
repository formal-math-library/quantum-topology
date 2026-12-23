/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.DrinfeldDoubleProperties.Statements
import Canon.Hopf.DrinfeldDoubleProperties.Proofs

example : type_of% @Hopf.DrinfeldDouble.exists_isRibbonElement_iff := @Hopf.DrinfeldDouble.exists_isRibbonElement_iff_proved
#print axioms Hopf.DrinfeldDouble.exists_isRibbonElement_iff_proved
