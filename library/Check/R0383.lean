/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Honeycomb.EffectiveModel.Statements
import Canon.Honeycomb.EffectiveModel.Proofs

example : type_of% @Honeycomb.fourthOrder_effectiveHamiltonian_toricCode := @Honeycomb.fourthOrder_effectiveHamiltonian_toricCode_proved
#print axioms Honeycomb.fourthOrder_effectiveHamiltonian_toricCode_proved
