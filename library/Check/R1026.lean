/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.DAHADeformation.Statements
import Canon.Skein.DAHADeformation.Proofs.FigureEight

example : type_of% @Skein.figureEight_daha_deformation := @Skein.figureEight_daha_deformation_proved
#print axioms Skein.figureEight_daha_deformation_proved
