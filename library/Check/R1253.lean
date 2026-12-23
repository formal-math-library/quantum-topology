/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChainFactorization.CharacterVariety.Statements
import Canon.ChainFactorization.CharacterVariety.Proofs.FrobeniusEmbedding

example : type_of% @ChainFactorization.exists_frobenius_central_embedding := @ChainFactorization.exists_frobenius_central_embedding_proved
#print axioms ChainFactorization.exists_frobenius_central_embedding_proved
