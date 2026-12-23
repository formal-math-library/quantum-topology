/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Detection.Statements
import Canon.Khovanov.Detection.Proofs.LeftTrefoil

example : type_of% @KhovanovB.isotopic_leftTrefoil_of_homology := @KhovanovB.isotopic_leftTrefoil_of_homology_proved
#print axioms KhovanovB.isotopic_leftTrefoil_of_homology_proved
