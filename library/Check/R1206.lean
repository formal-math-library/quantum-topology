/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tilting.Unitary.Statements
import Canon.Tilting.Unitary.Proofs.StrictModel

example : type_of% @Tilting.exists_strict_cstar_model := @Tilting.exists_strict_cstar_model_proved
#print axioms Tilting.exists_strict_cstar_model_proved
