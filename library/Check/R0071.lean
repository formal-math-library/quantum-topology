/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Structure.Statements
import Canon.Skein.Structure.Proofs.Rank

example : type_of% @Skein.SkeinAlgebra.rankOverCenter_eq := @Skein.SkeinAlgebra.rankOverCenter_eq_proved
#print axioms Skein.SkeinAlgebra.rankOverCenter_eq_proved
