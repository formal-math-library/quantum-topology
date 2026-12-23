/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.Tau.Statements
import Canon.KnotFloer.Tau.Proofs.Additive

example : type_of% @KnotFloer.isTau_additive_and_exists_addMonoidHom := @KnotFloer.isTau_additive_and_exists_addMonoidHom_proved
#print axioms KnotFloer.isTau_additive_and_exists_addMonoidHom_proved
