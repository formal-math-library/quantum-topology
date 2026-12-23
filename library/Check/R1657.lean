/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FieldTheory.BVBFV.AbelianBFGluing.Statements
import Canon.FieldTheory.BVBFV.AbelianBFGluing.Proofs

example : type_of% @BVBFV.abelianBF_gluing := @BVBFV.abelianBF_gluing_proved
#print axioms BVBFV.abelianBF_gluing_proved
