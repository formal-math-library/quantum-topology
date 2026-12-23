/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.PrincipalGraph.Statements
import Canon.Subfactor.PrincipalGraph.Proofs.IndexGap

example : type_of% @Subfactor.le_jonesIndex_of_isFiniteDepth_of_four_lt := @Subfactor.le_jonesIndex_of_isFiniteDepth_of_four_lt_proved
#print axioms Subfactor.le_jonesIndex_of_isFiniteDepth_of_four_lt_proved
