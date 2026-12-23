/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.ADE.Statements
import Canon.Subfactor.ADE.Proofs.IndexBelowFour

example : type_of% @Subfactor.underlyingIsomorphic_ade_of_jonesIndex_lt_four := @Subfactor.underlyingIsomorphic_ade_of_jonesIndex_lt_four_proved
#print axioms Subfactor.underlyingIsomorphic_ade_of_jonesIndex_lt_four_proved
