/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.DAHADeformation.Statements
import Canon.Skein.DAHADeformation.Proofs.TorusKnotDeformation

example : type_of% @Skein.torusKnot_daha_deformation := @Skein.torusKnot_daha_deformation_proved
#print axioms Skein.torusKnot_daha_deformation_proved
