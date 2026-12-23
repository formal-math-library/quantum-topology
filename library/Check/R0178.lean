/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BarNatan.GradedHomology.Statements
import Canon.BarNatan.GradedHomology.Proofs.Theorem

example : type_of% @BarNatan.khovanovHomology_functorial_up_to_sign := @BarNatan.khovanovHomology_functorial_up_to_sign_proved
#print axioms BarNatan.khovanovHomology_functorial_up_to_sign_proved
