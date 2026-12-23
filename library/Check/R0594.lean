/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.NicholsZoeller.Statements
import Canon.RingTheory.HopfAlgebra.NicholsZoeller.Proofs

example : type_of% @HopfAlgebra.IsHopfSubalgebra.finrank_dvd := @HopfAlgebra.IsHopfSubalgebra.finrank_dvd_proved
#print axioms HopfAlgebra.IsHopfSubalgebra.finrank_dvd_proved
