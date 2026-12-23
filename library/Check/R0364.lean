/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StrandChord.Associator.Statements
import Canon.StrandChord.Associator.Proofs.KnizhnikZamolodchikov

example : type_of% @StrandChord.isAssociator_kzAssociator := @StrandChord.isAssociator_kzAssociator_proved
#print axioms StrandChord.isAssociator_kzAssociator_proved
