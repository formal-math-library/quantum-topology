/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Detection.Statements
import Canon.Khovanov.Detection.Proofs.FigureEight

example : type_of% @KhovanovB.isotopic_figureEight_of_homology := @KhovanovB.isotopic_figureEight_of_homology_proved
#print axioms KhovanovB.isotopic_figureEight_of_homology_proved
