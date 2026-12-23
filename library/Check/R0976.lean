/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.PiecewiseLinear.Triangulated.Statements
import Canon.Topology.PiecewiseLinear.Triangulated.Proofs

example : type_of% @Pachner.exists_bistellar_chain_of_plEquiv := @Pachner.exists_bistellar_chain_of_plEquiv_proved
#print axioms Pachner.exists_bistellar_chain_of_plEquiv_proved
