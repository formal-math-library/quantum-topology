/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KashiwaraVergne.Solution.Statements
import Canon.KashiwaraVergne.Solution.Proofs

example : type_of% @KV.exists_symmetric_solution := @KV.exists_symmetric_solution_proved
#print axioms KV.exists_symmetric_solution_proved
