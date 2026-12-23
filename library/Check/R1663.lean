/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InstantonFloer.Admissible.KnotHomology.Statements
import Canon.InstantonFloer.Admissible.KnotHomology.Proofs.Fibred

example : type_of% @InstantonFloer.Admissible.KnotData.isFibred_iff := @InstantonFloer.Admissible.KnotData.isFibred_iff_proved
#print axioms InstantonFloer.Admissible.KnotData.isFibred_iff_proved
