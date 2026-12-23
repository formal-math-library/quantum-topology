/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Statements
import Canon.Bordism.Higher.CobordismHypothesis.Proofs

example : type_of% @HigherBord.cobordism_hypothesis_framed := @HigherBord.cobordism_hypothesis_framed_proved
#print axioms HigherBord.cobordism_hypothesis_framed_proved
