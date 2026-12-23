/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RelativeModular.UnrolledSl2.Statements
import Canon.RelativeModular.UnrolledSl2.Proofs

example : type_of% @QuantumGroup.UnrolledSl2.isRelativeModular_weightModule := @QuantumGroup.UnrolledSl2.isRelativeModular_weightModule_proved
#print axioms QuantumGroup.UnrolledSl2.isRelativeModular_weightModule_proved
