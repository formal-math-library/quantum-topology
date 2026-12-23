/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.HernandezLeclerc.Statements
import Canon.QuantumGroup.HernandezLeclerc.Proofs.CategoryOneRing

example : type_of% @QuantumGroup.QuantumAffine.exists_classRingIso_categoryC_one := @QuantumGroup.QuantumAffine.exists_classRingIso_categoryC_one_proved
#print axioms QuantumGroup.QuantumAffine.exists_classRingIso_categoryC_one_proved
