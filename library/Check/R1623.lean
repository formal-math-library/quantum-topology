/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HeegaardFloer.SurgeryTriangle.Statements
import Canon.HeegaardFloer.SurgeryTriangle.Proofs

example : type_of% @HeegaardFloer.exists_surgery_exact_triangle := @HeegaardFloer.exists_surgery_exact_triangle_proved
#print axioms HeegaardFloer.exists_surgery_exact_triangle_proved
