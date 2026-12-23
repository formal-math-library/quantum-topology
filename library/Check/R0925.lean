/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SemisimpleFrobenius.Statements
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.SteinbergTheorem

example : type_of% @QuantumGroup.CartanDatum.steinberg_tensor_product := @QuantumGroup.CartanDatum.steinberg_tensor_product_proved
#print axioms QuantumGroup.CartanDatum.steinberg_tensor_product_proved
