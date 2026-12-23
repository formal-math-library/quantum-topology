/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.TorsionOrder.Statements
import Canon.KnotFloer.TorsionOrder.Proofs

example : type_of% @KnotFloer.torsionOrder_le_bridgeNumber_sub_one := @KnotFloer.torsionOrder_le_bridgeNumber_sub_one_proved
#print axioms KnotFloer.torsionOrder_le_bridgeNumber_sub_one_proved
