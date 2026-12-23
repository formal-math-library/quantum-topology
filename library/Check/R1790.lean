/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DerivedGeometry.Ran.Statements
import Canon.DerivedGeometry.Ran.Proofs

example : type_of% @DerivedGeometry.ran_space_isContractible := @DerivedGeometry.ran_space_isContractible_proved
#print axioms DerivedGeometry.ran_space_isContractible_proved
