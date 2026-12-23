/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Khovanov.ArcAlgebra.Proofs.Invariance

example : type_of% @KhovanovArc.tangleComplex_invariant := @KhovanovArc.tangleComplex_invariant_proved
#print axioms KhovanovArc.tangleComplex_invariant_proved
