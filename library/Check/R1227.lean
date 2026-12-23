/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Hyperbolic.Rigidity.Proofs.FiniteVolume

example : type_of% @Hyperbolic.isometric_and_invariants_eq := @Hyperbolic.isometric_and_invariants_eq_proved
#print axioms Hyperbolic.isometric_and_invariants_eq_proved
