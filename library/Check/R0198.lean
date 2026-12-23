/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.PrincipalGraph.Statements
import Canon.Subfactor.PrincipalGraph.Proofs.AsaedaHaagerup

example : type_of% @Subfactor.exists_isFiniteDepth_jonesIndex_eq := @Subfactor.exists_isFiniteDepth_jonesIndex_eq_proved
#print axioms Subfactor.exists_isFiniteDepth_jonesIndex_eq_proved
