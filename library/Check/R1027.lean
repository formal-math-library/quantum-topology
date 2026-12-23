/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.DAHADeformation.Statements
import Canon.Skein.DAHADeformation.Proofs

example : type_of% @Skein.twoBridge_spherical_daha_deformation := @Skein.twoBridge_spherical_daha_deformation_proved
#print axioms Skein.twoBridge_spherical_daha_deformation_proved
