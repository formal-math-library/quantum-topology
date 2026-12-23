/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.RogerYang.ClassicalLimit.Statements
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.Laurent

example : type_of% @Skein.RogerYang.classicalLimit_isPoissonMap := @Skein.RogerYang.classicalLimit_isPoissonMap_proved
#print axioms Skein.RogerYang.classicalLimit_isPoissonMap_proved
