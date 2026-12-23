/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.LeftCanonicalForm.Statements
import Canon.Garside.LeftCanonicalForm.Proofs

example : type_of% @Braid.existsUnique_left_canonical_form := @Braid.existsUnique_left_canonical_form_proved
#print axioms Braid.existsUnique_left_canonical_form_proved
