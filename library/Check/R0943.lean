/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumModular.Form.Statements
import Canon.QuantumModular.Form.Proofs.StrangeIdentity

example : type_of% @QuantumModular.zagier_strangeIdentity := @QuantumModular.zagier_strangeIdentity_proved
#print axioms QuantumModular.zagier_strangeIdentity_proved
