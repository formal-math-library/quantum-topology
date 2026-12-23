/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Anyon.Ising.Statements
import Canon.Anyon.Ising.Proofs

example : type_of% @Anyon.Ising.kitaev_sixteenfold_way := @Anyon.Ising.kitaev_sixteenfold_way_proved
#print axioms Anyon.Ising.kitaev_sixteenfold_way_proved
