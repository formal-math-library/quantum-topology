/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StrandChord.Associator.Statements
import Canon.StrandChord.Associator.Proofs.TwistClassification

example : type_of% @StrandChord.exists_rational_associator := @StrandChord.exists_rational_associator_proved
#print axioms StrandChord.exists_rational_associator_proved
