/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.PrincipalGraph.Statements
import Canon.Subfactor.PrincipalGraph.Proofs.Haagerup

example : type_of% @Subfactor.exists_isPrincipalGraph_haagerup := @Subfactor.exists_isPrincipalGraph_haagerup_proved
#print axioms Subfactor.exists_isPrincipalGraph_haagerup_proved
