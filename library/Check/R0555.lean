/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.SU2Rep.SymplecticVolume.Statements
import Canon.SU2Rep.SymplecticVolume.Proofs

example : type_of% @WRT.tendsto_eval_linkTrace_surface_prod_circle := @WRT.tendsto_eval_linkTrace_surface_prod_circle_proved
#print axioms WRT.tendsto_eval_linkTrace_surface_prod_circle_proved
