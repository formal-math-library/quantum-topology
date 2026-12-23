/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.Classical.LineExtension.Statements
import Canon.ChernSimons.Classical.LineExtension.Proofs.Hermitian

example : type_of% @ChernSimons.chernSimons_lineExtension := @ChernSimons.chernSimons_lineExtension_proved
#print axioms ChernSimons.chernSimons_lineExtension_proved
