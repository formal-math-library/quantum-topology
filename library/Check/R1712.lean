/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DehnSurgery.LensSpaceRealization.Statements
import Canon.DehnSurgery.LensSpaceRealization.Proofs.Classification

example : type_of% @Knot.exists_lensSpace_surgery_iff_berge_diffeomorph := @Knot.exists_lensSpace_surgery_iff_berge_diffeomorph_proved
#print axioms Knot.exists_lensSpace_surgery_iff_berge_diffeomorph_proved
