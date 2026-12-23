/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Odd.Invariance.Statements
import Canon.Khovanov.Odd.Invariance.Proofs

example : type_of% @OddKhovanov.nonempty_homology_addEquiv_of_isDiagramOfSphere := @OddKhovanov.nonempty_homology_addEquiv_of_isDiagramOfSphere_proved
#print axioms OddKhovanov.nonempty_homology_addEquiv_of_isDiagramOfSphere_proved
