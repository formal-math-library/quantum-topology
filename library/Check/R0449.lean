/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.MarkovTrace.Statements
import Canon.Homfly.MarkovTrace.Proofs

example : type_of% @Homfly.exists_positive_markovTrace_skeinLimit := @Homfly.exists_positive_markovTrace_skeinLimit_proved
#print axioms Homfly.exists_positive_markovTrace_skeinLimit_proved
