/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DrinfeldCategory.TwistEquivalence.Statements
import Canon.DrinfeldCategory.TwistEquivalence.Proofs

example : type_of% @QuantumGroup.UhComp.exists_twist_equivalence := @QuantumGroup.UhComp.exists_twist_equivalence_proved
#print axioms QuantumGroup.UhComp.exists_twist_equivalence_proved
