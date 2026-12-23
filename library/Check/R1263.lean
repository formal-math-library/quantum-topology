/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.KTheory.ExtendedBloch.Statements
import Canon.RingTheory.KTheory.ExtendedBloch.Proofs

example : type_of% @ExtendedBloch.rogers_descends := @ExtendedBloch.rogers_descends_proved
#print axioms ExtendedBloch.rogers_descends_proved
