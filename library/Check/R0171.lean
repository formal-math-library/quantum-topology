/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.Amenable.Statements
import Canon.Subfactor.Amenable.Proofs

example : type_of% @Subfactor.sq_graphNorm_le_jonesIndex := @Subfactor.sq_graphNorm_le_jonesIndex_proved
#print axioms Subfactor.sq_graphNorm_le_jonesIndex_proved
