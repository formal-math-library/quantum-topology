/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.EvenPartAlgebra.Statements
import Canon.Subfactor.EvenPartAlgebra.Proofs

example : type_of% @Subfactor.exists_isIrreducible_of_internalEnd := @Subfactor.exists_isIrreducible_of_internalEnd_proved
#print axioms Subfactor.exists_isIrreducible_of_internalEnd_proved
