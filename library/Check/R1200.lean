/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.Dichromatic.Statements
import Canon.QuantumInvariant.Dichromatic.Proofs.FiniteGroup

example : type_of% @Dichromatic.isInvariant_iff_card_hom_fundamentalGroup := @Dichromatic.isInvariant_iff_card_hom_fundamentalGroup_proved
#print axioms Dichromatic.isInvariant_iff_card_hom_fundamentalGroup_proved
