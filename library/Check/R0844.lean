/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kirby.ZeroTrace.Statements
import Canon.Kirby.ZeroTrace.Proofs

example : type_of% @Knot.trace_embedding_lemma := @Knot.trace_embedding_lemma_proved
#print axioms Knot.trace_embedding_lemma_proved
