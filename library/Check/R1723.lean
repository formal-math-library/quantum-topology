/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TopologicalTheories.Excision.Statements
import Canon.TopologicalTheories.Excision.Proofs

example : type_of% @FarTopology.Excision.torusExcision_twisted := @FarTopology.Excision.torusExcision_twisted_proved
#print axioms FarTopology.Excision.torusExcision_twisted_proved
