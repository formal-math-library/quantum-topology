/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Khovanov.ArcAlgebra.Proofs.Centre

example : type_of% @KhovanovArc.centre_equiv_cohomology := @KhovanovArc.centre_equiv_cohomology_proved
#print axioms KhovanovArc.centre_equiv_cohomology_proved
