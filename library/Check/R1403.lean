/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.KirillovReshetikhin.Statements
import Canon.QuantumGroup.KirillovReshetikhin.Proofs.FermionicFormula

example : type_of% @QuantumGroup.kirillovReshetikhin_fermionicFormula := @QuantumGroup.kirillovReshetikhin_fermionicFormula_proved
#print axioms QuantumGroup.kirillovReshetikhin_fermionicFormula_proved
