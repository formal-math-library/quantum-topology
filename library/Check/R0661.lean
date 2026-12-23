/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.AnnulusSkein.Statements
import Canon.Homfly.AnnulusSkein.Proofs

example : type_of% @Homfly.Annulus.exists_mul_comm := @Homfly.Annulus.exists_mul_comm_proved
#print axioms Homfly.Annulus.exists_mul_comm_proved
