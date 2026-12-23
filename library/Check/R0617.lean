/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.AnnularComplex.Statements
import Canon.Khovanov.AnnularComplex.Proofs

example : type_of% @KhovanovB.signedDifferential_mem_annularFiltration := @KhovanovB.signedDifferential_mem_annularFiltration_proved
#print axioms KhovanovB.signedDifferential_mem_annularFiltration_proved
