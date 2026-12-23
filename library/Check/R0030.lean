/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.Index.Statements
import Canon.Subfactor.Index.Proofs

example : type_of% @VonNeumannAlgebra.jonesIndex_values := @VonNeumannAlgebra.jonesIndex_values_proved
#print axioms VonNeumannAlgebra.jonesIndex_values_proved
