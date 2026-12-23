/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Relative.Statements
import Canon.Skein.Relative.Proofs

example : type_of% @Skein.relSkeinModule_iBundle_free_basis := @Skein.relSkeinModule_iBundle_free_basis_proved
#print axioms Skein.relSkeinModule_iBundle_free_basis_proved
