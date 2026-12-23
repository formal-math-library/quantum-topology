/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BorderedFloer.Invariants.Statements
import Canon.BorderedFloer.Invariants.Proofs.TypeDInvariance

example : type_of% @BorderedFloer.typeDStructure_invariant := @BorderedFloer.typeDStructure_invariant_proved
#print axioms BorderedFloer.typeDStructure_invariant_proved
