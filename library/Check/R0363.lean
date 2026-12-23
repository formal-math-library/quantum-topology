/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StrandChord.Associator.Statements
import Canon.StrandChord.Associator.Proofs.TwistClassification

example : type_of% @StrandChord.twist_classification := @StrandChord.twist_classification_proved
#print axioms StrandChord.twist_classification_proved
