/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LMO.Invariant.Statements
import Canon.LMO.Invariant.Proofs

example : type_of% @LMO.omega_eq_of_homeomorphPreserves := @LMO.omega_eq_of_homeomorphPreserves_proved
#print axioms LMO.omega_eq_of_homeomorphPreserves_proved
