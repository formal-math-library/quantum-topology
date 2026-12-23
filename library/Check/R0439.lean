/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.ShortCircuit.Statements
import Canon.Braid.ShortCircuit.Proofs

example : type_of% @Braid.gammaEquivalent_classes_commGroup := @Braid.gammaEquivalent_classes_commGroup_proved
#print axioms Braid.gammaEquivalent_classes_commGroup_proved
