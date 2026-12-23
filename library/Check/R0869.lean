/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SchurWeyl.Statements
import Canon.QuantumGroup.SchurWeyl.Proofs.DoubleCentralizer

example : type_of% @QuantumGroup.hecke_gl_commute := @QuantumGroup.hecke_gl_commute_proved
#print axioms QuantumGroup.hecke_gl_commute_proved
