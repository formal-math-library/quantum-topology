/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Goldman.Ergodicity.Statements
import Canon.Goldman.Ergodicity.Proofs.Invariance

example : type_of% @Goldman.mappingClassGroup_preserves_goldmanMeasure := @Goldman.mappingClassGroup_preserves_goldmanMeasure_proved
#print axioms Goldman.mappingClassGroup_preserves_goldmanMeasure_proved
