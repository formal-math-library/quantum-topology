/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumModular.Form.Statements
import Canon.QuantumModular.Form.Proofs.TorusKnot

example : type_of% @QuantumModular.kashaev_torusKnot_radialLimit := @QuantumModular.kashaev_torusKnot_radialLimit_proved
#print axioms QuantumModular.kashaev_torusKnot_radialLimit_proved
