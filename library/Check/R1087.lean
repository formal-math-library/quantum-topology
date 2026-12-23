/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.EllipticHall.CableInvariant.Statements
import Canon.EllipticHall.CableInvariant.Proofs

example : type_of% @EllipticHall.HallAlgebra.eval_cable_eq_iteratedJonesValue := @EllipticHall.HallAlgebra.eval_cable_eq_iteratedJonesValue_proved
#print axioms EllipticHall.HallAlgebra.eval_cable_eq_iteratedJonesValue_proved
