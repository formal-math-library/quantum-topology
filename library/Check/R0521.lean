/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.UnknotDetection.Statements
import Canon.Khovanov.UnknotDetection.Proofs

example : type_of% @KhovanovB.isotopic_unknot_iff_reducedHomology_addEquiv_int := @KhovanovB.isotopic_unknot_iff_reducedHomology_addEquiv_int_proved
#print axioms KhovanovB.isotopic_unknot_iff_reducedHomology_addEquiv_int_proved
