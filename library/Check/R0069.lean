/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.ReducedSkein.Statements
import Canon.Skein.ReducedSkein.Proofs.Main

example : type_of% @Skein.ReducedSkeinAlgebra.finiteType_and_isOreDomain := @Skein.ReducedSkeinAlgebra.finiteType_and_isOreDomain_proved
#print axioms Skein.ReducedSkeinAlgebra.finiteType_and_isOreDomain_proved
