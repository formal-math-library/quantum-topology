/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RepresentationTheory.Unicity.Statements
import Canon.RepresentationTheory.Unicity.Proofs

example : type_of% @MatrixRep.unicity_of_isPrimeRing := @MatrixRep.unicity_of_isPrimeRing_proved
#print axioms MatrixRep.unicity_of_isPrimeRing_proved
