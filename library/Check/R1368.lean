/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Goldman.Ergodicity.Statements
import Canon.Goldman.Ergodicity.Proofs.SU2

example : type_of% @Goldman.mappingClassGroup_ergodic_su2 := @Goldman.mappingClassGroup_ergodic_su2_proved
#print axioms Goldman.mappingClassGroup_ergodic_su2_proved
