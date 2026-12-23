/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ReshetikhinTuraev.Refined.Statements
import Canon.ReshetikhinTuraev.Refined.Proofs.Fermion

example : type_of% @ReshetikhinTuraev.fermion_spin_refinement := @ReshetikhinTuraev.fermion_spin_refinement_proved
#print axioms ReshetikhinTuraev.fermion_spin_refinement_proved
