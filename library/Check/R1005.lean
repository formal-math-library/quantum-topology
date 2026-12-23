/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Spider.G2Functor.Statements
import Canon.Skein.Spider.G2Functor.Proofs

example : type_of% @Skein.G2.spiderFunctor_equivalence := @Skein.G2.spiderFunctor_equivalence_proved
#print axioms Skein.G2.spiderFunctor_equivalence_proved
