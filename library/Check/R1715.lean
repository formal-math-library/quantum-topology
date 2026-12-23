/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Detection.Statements
import Canon.Khovanov.Detection.Proofs.RightTrefoil

example : type_of% @KhovanovB.isotopic_rightTrefoil_of_homology := @KhovanovB.isotopic_rightTrefoil_of_homology_proved
#print axioms KhovanovB.isotopic_rightTrefoil_of_homology_proved
