/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.Embedding.Statements
import Canon.Garside.Embedding.Proofs

example : type_of% @Braid.positiveBraidMonoid_embedding := @Braid.positiveBraidMonoid_embedding_proved
#print axioms Braid.positiveBraidMonoid_embedding_proved
