/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Unitary.Statements
import Canon.Tilting.Unitary.Proofs.Positive

example : type_of% @Tilting.exists_dagger_forms_positive := @Tilting.exists_dagger_forms_positive_proved
#print axioms Tilting.exists_dagger_forms_positive_proved
