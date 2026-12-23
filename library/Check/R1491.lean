/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.Classical.Line.Statements
import Canon.ChernSimons.Classical.Line.Proofs

example : type_of% @ChernSimons.chernSimons_line := @ChernSimons.chernSimons_line_proved
#print axioms ChernSimons.chernSimons_line_proved
