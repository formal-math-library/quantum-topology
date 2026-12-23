/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.Unified.Statements
import Canon.WRT.Unified.Proofs.OhtsukiSeries

example : type_of% @WRT.map_eq_map_taylor_of_isOhtsukiSeries := @WRT.map_eq_map_taylor_of_isOhtsukiSeries_proved
#print axioms WRT.map_eq_map_taylor_of_isOhtsukiSeries_proved
