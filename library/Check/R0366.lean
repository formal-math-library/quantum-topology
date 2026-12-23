/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KacMoody.HalfDecategorification.Statements
import Canon.KacMoody.HalfDecategorification.Proofs

example : type_of% @KacMoody.exists_ringHom_divClass := @KacMoody.exists_ringHom_divClass_proved
#print axioms KacMoody.exists_ringHom_divClass_proved
