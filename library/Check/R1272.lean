/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.YifiedHomology.Statements
import Canon.Soergel.YifiedHomology.Proofs.Lefschetz

example : type_of% @Soergel.reduced_homology_qt_symmetry := @Soergel.reduced_homology_qt_symmetry_proved
#print axioms Soergel.reduced_homology_qt_symmetry_proved
