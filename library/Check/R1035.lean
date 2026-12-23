/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.CutSystem.Statements
import Canon.Surface.CutSystem.Proofs

example : type_of% @Surface.CutSystem.isSimplyConnectedWith_cells := @Surface.CutSystem.isSimplyConnectedWith_cells_proved
#print axioms Surface.CutSystem.isSimplyConnectedWith_cells_proved
