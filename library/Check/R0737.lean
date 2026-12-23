/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumDModule.Statements
import Canon.QuantumGroup.QuantumDModule.Proofs.HeckeDAHA

example : type_of% @QuantumGroup.SlN.hecke_and_daha_factorisation := @QuantumGroup.SlN.hecke_and_daha_factorisation_proved
#print axioms QuantumGroup.SlN.hecke_and_daha_factorisation_proved
