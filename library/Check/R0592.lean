/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.NicholsZoeller.Statements
import Canon.RingTheory.HopfAlgebra.NicholsZoeller.Proofs

example : type_of% @HopfAlgebra.IsHopfSubalgebra.free_left := @HopfAlgebra.IsHopfSubalgebra.free_left_proved
#print axioms HopfAlgebra.IsHopfSubalgebra.free_left_proved
