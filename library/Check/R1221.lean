/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KTheory.RealK.Statements
import Canon.KTheory.RealK.Proofs

example : type_of% @KTheory.momentum_periodicity := @KTheory.momentum_periodicity_proved
#print axioms KTheory.momentum_periodicity_proved
