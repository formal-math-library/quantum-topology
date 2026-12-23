/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.OpenClosed.InducedMaps.Statements
import Canon.Bordism.OpenClosed.InducedMaps.Proofs

example : type_of% @OpenClosedTQFT.exists_algebraicData := @OpenClosedTQFT.exists_algebraicData_proved
#print axioms OpenClosedTQFT.exists_algebraicData_proved
