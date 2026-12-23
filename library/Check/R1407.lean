/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumHyperbolic.StateSum.Statements
import Canon.QuantumHyperbolic.StateSum.Proofs.KnotKashaev

example : type_of% @QuantumHyperbolic.stateSum_knot_eq_kashaev := @QuantumHyperbolic.stateSum_knot_eq_kashaev_proved
#print axioms QuantumHyperbolic.stateSum_knot_eq_kashaev_proved
