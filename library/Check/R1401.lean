/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.KirillovReshetikhin.Statements
import Canon.QuantumGroup.KirillovReshetikhin.Proofs.TSystem

example : type_of% @QuantumGroup.kirillovReshetikhin_tSystem := @QuantumGroup.kirillovReshetikhin_tSystem_proved
#print axioms QuantumGroup.kirillovReshetikhin_tSystem_proved
