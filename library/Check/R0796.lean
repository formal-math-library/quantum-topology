/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Khovanov.ArcAlgebra.Proofs.Link

example : type_of% @KhovanovArc.tangleComplex_link := @KhovanovArc.tangleComplex_link_proved
#print axioms KhovanovArc.tangleComplex_link_proved
