/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.KirillovReshetikhin.Statements
import Canon.QuantumGroup.KirillovReshetikhin.Proofs.QSystem

example : type_of% @QuantumGroup.kirillovReshetikhin_qSystem := @QuantumGroup.kirillovReshetikhin_qSystem_proved
#print axioms QuantumGroup.kirillovReshetikhin_qSystem_proved
