/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.SkeinModule.Statements
import Canon.Homfly.SkeinModule.Proofs

example : type_of% @Homfly.skeinModule_free_of_rank_one := @Homfly.skeinModule_free_of_rank_one_proved
#print axioms Homfly.skeinModule_free_of_rank_one_proved
