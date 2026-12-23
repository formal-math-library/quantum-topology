/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.CurrentAlgebraAction.Statements
import Canon.Khovanov.CurrentAlgebraAction.Proofs

example : type_of% @KhovanovB.exists_isAnnularAction_and_equivariant := @KhovanovB.exists_isAnnularAction_and_equivariant_proved
#print axioms KhovanovB.exists_isAnnularAction_and_equivariant_proved
