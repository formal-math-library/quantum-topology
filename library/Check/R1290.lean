/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.LegoTeichmuller.Statements
import Canon.Surface.LegoTeichmuller.Proofs.Connectivity

example : type_of% @Surface.legoGraph_connected := @Surface.legoGraph_connected_proved
#print axioms Surface.legoGraph_connected_proved
