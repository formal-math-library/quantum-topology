/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Khovanov.ArcAlgebra.Proofs.Stack

example : type_of% @KhovanovArc.tangleComplex_stack := @KhovanovArc.tangleComplex_stack_proved
#print axioms KhovanovArc.tangleComplex_stack_proved
