/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BorderedFloer.Invariants.Statements
import Canon.BorderedFloer.Invariants.Proofs.Invariance

example : type_of% @BorderedFloer.typeAModule_invariant := @BorderedFloer.typeAModule_invariant_proved
#print axioms BorderedFloer.typeAModule_invariant_proved
