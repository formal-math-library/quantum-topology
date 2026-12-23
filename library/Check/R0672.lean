/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.Modulus.Statements
import Canon.Hopf.Modulus.Proofs

example : type_of% @Hopf.exists_radford_antipode_iterate_four := @Hopf.exists_radford_antipode_iterate_four_proved
#print axioms Hopf.exists_radford_antipode_iterate_four_proved
