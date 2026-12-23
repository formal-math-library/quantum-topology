/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.AzumayaLocus.Statements
import Canon.Skein.AzumayaLocus.Proofs.Smooth

example : type_of% @Skein.SkeinAlgebra.smoothLocus_subset_azumayaLocus := @Skein.SkeinAlgebra.smoothLocus_subset_azumayaLocus_proved
#print axioms Skein.SkeinAlgebra.smoothLocus_subset_azumayaLocus_proved
