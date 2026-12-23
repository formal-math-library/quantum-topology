/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CGP.SurgeryInvariant.Statements
import Canon.CGP.SurgeryInvariant.Proofs

example : type_of% @CGP.existsUnique_isSurgeryValue := @CGP.existsUnique_isSurgeryValue_proved
#print axioms CGP.existsUnique_isSurgeryValue_proved
