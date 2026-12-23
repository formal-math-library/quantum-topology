/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.EmbeddedContact.Equivalence.Statements
import Canon.EmbeddedContact.Equivalence.Proofs.CheckHomology

example : type_of% @EmbeddedContact.exists_addEquiv_isCheckHomologyModTwo := @EmbeddedContact.exists_addEquiv_isCheckHomologyModTwo_proved
#print axioms EmbeddedContact.exists_addEquiv_isCheckHomologyModTwo_proved
