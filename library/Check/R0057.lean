/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.DehnLemma.Statements
import Canon.Manifold3.DehnLemma.Proofs

example : type_of% @Manifold3.dehn_lemma := @Manifold3.dehn_lemma_proved
#print axioms Manifold3.dehn_lemma_proved
