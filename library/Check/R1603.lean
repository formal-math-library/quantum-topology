/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FieldTheory.BV.LocalConstancy.Statements
import Canon.FieldTheory.BV.LocalConstancy.Proofs

example : type_of% @BVTheory.observables_isLocallyConstantOnBalls := @BVTheory.observables_isLocallyConstantOnBalls_proved
#print axioms BVTheory.observables_isLocallyConstantOnBalls_proved
