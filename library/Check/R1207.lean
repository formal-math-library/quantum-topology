/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Unitary.Statements
import Canon.Tilting.Unitary.Proofs.Modular

example : type_of% @Tilting.exists_isUnitaryModular := @Tilting.exists_isUnitaryModular_proved
#print axioms Tilting.exists_isUnitaryModular_proved
