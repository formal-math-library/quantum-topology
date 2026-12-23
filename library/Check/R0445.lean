/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Clasper.Vassiliev.Statements
import Canon.Clasper.Vassiliev.Proofs

example : type_of% @Clasper.Link.CEquivalent.vEquivalent := @Clasper.Link.CEquivalent.vEquivalent_proved
#print axioms Clasper.Link.CEquivalent.vEquivalent_proved
