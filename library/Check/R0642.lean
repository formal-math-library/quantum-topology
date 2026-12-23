/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.RibbonConcordance.Statements
import Canon.Khovanov.RibbonConcordance.Proofs.Injective

example : type_of% @KhovanovB.homologyMap_injective_of_isRibbonConcordance := @KhovanovB.homologyMap_injective_of_isRibbonConcordance_proved
#print axioms KhovanovB.homologyMap_injective_of_isRibbonConcordance_proved
