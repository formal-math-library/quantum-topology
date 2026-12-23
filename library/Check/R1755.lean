/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.DGCategory.Statements
import Canon.DerivedGeometry.DGCategory.Proofs

example : type_of% @DerivedGeometry.dgCategories_modules_over_vect := @DerivedGeometry.dgCategories_modules_over_vect_proved
#print axioms DerivedGeometry.dgCategories_modules_over_vect_proved
