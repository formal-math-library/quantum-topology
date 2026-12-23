/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.ADE.Statements
import Canon.Subfactor.ADE.Proofs.NoDOdd

example : type_of% @Subfactor.not_underlyingIsomorphic_dOdd_or_eSeven := @Subfactor.not_underlyingIsomorphic_dOdd_or_eSeven_proved
#print axioms Subfactor.not_underlyingIsomorphic_dOdd_or_eSeven_proved
