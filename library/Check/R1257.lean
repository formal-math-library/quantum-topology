/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.QuantumFrobenius.Statements
import Canon.Skein.QuantumFrobenius.Proofs

example : type_of% @Skein.SkeinAlgebra.exists_natural_central_chebyshevEmbedding := @Skein.SkeinAlgebra.exists_natural_central_chebyshevEmbedding_proved
#print axioms Skein.SkeinAlgebra.exists_natural_central_chebyshevEmbedding_proved
