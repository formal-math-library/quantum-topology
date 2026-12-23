/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TwoBridgeLink.Statements
import Canon.Knot.TwoBridgeLink.Proofs.OrientedEquivalence

example : type_of% @Knot.orientedLinkEquivalent_of_isSchubertTwoBridge := @Knot.orientedLinkEquivalent_of_isSchubertTwoBridge_proved
#print axioms Knot.orientedLinkEquivalent_of_isSchubertTwoBridge_proved
