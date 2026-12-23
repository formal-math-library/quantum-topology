/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DrinfeldCategory.Associator.Statements
import Canon.DrinfeldCategory.Associator.Proofs

example : type_of% @LieAlgebra.exists_isDrinfeldAssociator_unique_up_to_twist := @LieAlgebra.exists_isDrinfeldAssociator_unique_up_to_twist_proved
#print axioms LieAlgebra.exists_isDrinfeldAssociator_unique_up_to_twist_proved
