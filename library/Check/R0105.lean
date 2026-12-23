/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TorusThreaded.Statements
import Canon.Skein.TorusThreaded.Proofs

example : type_of% @Skein.exists_algEquiv_symmetricSubalgebra_detForm := @Skein.exists_algEquiv_symmetricSubalgebra_detForm_proved
#print axioms Skein.exists_algEquiv_symmetricSubalgebra_detForm_proved
