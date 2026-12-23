/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.IBundle.Statements
import Canon.Skein.IBundle.Proofs

example : type_of% @Skein.skeinModule_iBundle_basis := @Skein.skeinModule_iBundle_basis_proved
#print axioms Skein.skeinModule_iBundle_basis_proved
