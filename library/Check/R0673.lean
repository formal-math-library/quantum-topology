/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.HopfAlgebra.AntipodeOrder.Statements
import Canon.RingTheory.HopfAlgebra.AntipodeOrder.Proofs

example : type_of% @HopfAlgebra.exists_antipode_iterate_eq_id := @HopfAlgebra.exists_antipode_iterate_eq_id_proved
#print axioms HopfAlgebra.exists_antipode_iterate_eq_id_proved
