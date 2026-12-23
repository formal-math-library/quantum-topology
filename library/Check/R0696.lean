/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.SLnWeb.Statements
import Canon.Skein.SLnWeb.Proofs

example : type_of% @Skein.SLnWeb.exists_traceHom_surjective := @Skein.SLnWeb.exists_traceHom_surjective_proved
#print axioms Skein.SLnWeb.exists_traceHom_surjective_proved
