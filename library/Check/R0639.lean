/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.LocalCode.Tradeoff.Statements
import Canon.Quantum.LocalCode.Tradeoff.Proofs.Tradeoff

example : type_of% @Quantum.bravyiPoulinTerhal_tradeoff := @Quantum.bravyiPoulinTerhal_tradeoff_proved
#print axioms Quantum.bravyiPoulinTerhal_tradeoff_proved
