/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Topology.Homotopy.HomotopyCardinality.Statements
import Canon.Topology.Homotopy.HomotopyCardinality.Proofs

example : type_of% @Topology.hasFiniteTotalHomotopy_continuousMap := @Topology.hasFiniteTotalHomotopy_continuousMap_proved
#print axioms Topology.hasFiniteTotalHomotopy_continuousMap_proved
