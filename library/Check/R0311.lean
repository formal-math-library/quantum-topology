/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.LensSpaceKBSM.Statements
import Canon.Skein.LensSpaceKBSM.Proofs.FreeBasis

example : type_of% @Skein.skeinModule_lensSpace_free_basis := @Skein.skeinModule_lensSpace_free_basis_proved
#print axioms Skein.skeinModule_lensSpace_free_basis_proved
