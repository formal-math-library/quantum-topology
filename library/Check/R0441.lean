/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Clasper.PureBraid.Statements
import Canon.Clasper.PureBraid.Proofs

example : type_of% @Clasper.Link.cEquivalent_iff_pEquivalent := @Clasper.Link.cEquivalent_iff_pEquivalent_proved
#print axioms Clasper.Link.cEquivalent_iff_pEquivalent_proved
