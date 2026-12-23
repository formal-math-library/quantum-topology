/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FieldTheory.BV.QuantumObservables.Statements
import Canon.FieldTheory.BV.QuantumObservables.Proofs

example : type_of% @BVTheory.GaugeFixing.observables_isFlatDeformation := @BVTheory.GaugeFixing.observables_isFlatDeformation_proved
#print axioms BVTheory.GaugeFixing.observables_isFlatDeformation_proved
