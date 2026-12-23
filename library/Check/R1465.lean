/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.KnotCompactification.Statements
import Canon.Jacobi.KnotCompactification.Proofs

example : type_of% @Jacobi.exists_manifoldWithCorners_knotCompactification := @Jacobi.exists_manifoldWithCorners_knotCompactification_proved
#print axioms Jacobi.exists_manifoldWithCorners_knotCompactification_proved
