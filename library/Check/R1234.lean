/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SemiRestricted.Statements
import Canon.QuantumGroup.SemiRestricted.Proofs

example : type_of% @QuantumGroup.UnrolledSl2.isRelativeSpherical_weightModule := @QuantumGroup.UnrolledSl2.isRelativeSpherical_weightModule_proved
#print axioms QuantumGroup.UnrolledSl2.isRelativeSpherical_weightModule_proved
