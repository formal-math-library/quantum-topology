/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Casson.Morita.Statements
import Canon.Casson.Morita.Proofs.CoreCassonInvariant

example : type_of% @Surface.morita_coreCassonInvariant := @Surface.morita_coreCassonInvariant_proved
#print axioms Surface.morita_coreCassonInvariant_proved
