/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.YifiedHomology.Statements
import Canon.Soergel.YifiedHomology.Proofs

example : type_of% @Soergel.yified_homology_invariant := @Soergel.yified_homology_invariant_proved
#print axioms Soergel.yified_homology_invariant_proved
