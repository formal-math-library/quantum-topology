/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.SymmetricColoured.Statements
import Canon.Homfly.SymmetricColoured.Proofs

example : type_of% @Homfly.exists_recursion_symmetricColouredHomfly := @Homfly.exists_recursion_symmetricColouredHomfly_proved
#print axioms Homfly.exists_recursion_symmetricColouredHomfly_proved
