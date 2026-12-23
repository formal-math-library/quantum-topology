/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.HernandezLeclerc.Statements
import Canon.QuantumGroup.HernandezLeclerc.Proofs.MonoidalCategorification

example : type_of% @QuantumGroup.QuantumAffine.exists_clusterMonomials_eq_realSimple := @QuantumGroup.QuantumAffine.exists_clusterMonomials_eq_realSimple_proved
#print axioms QuantumGroup.QuantumAffine.exists_clusterMonomials_eq_realSimple_proved
