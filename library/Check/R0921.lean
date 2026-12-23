/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KZ.MalcevIso.Statements
import Canon.KZ.MalcevIso.Proofs

example : type_of% @KZ.exists_holonomyHom_completion_iso := @KZ.exists_holonomyHom_completion_iso_proved
#print axioms KZ.exists_holonomyHom_completion_iso_proved
