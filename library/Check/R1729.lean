/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.EmbeddedContact.Equivalence.Statements
import Canon.EmbeddedContact.Equivalence.Proofs.PlusHomology

example : type_of% @EmbeddedContact.exists_addEquiv_isSpinPlusHomology := @EmbeddedContact.exists_addEquiv_isSpinPlusHomology_proved
#print axioms EmbeddedContact.exists_addEquiv_isSpinPlusHomology_proved
