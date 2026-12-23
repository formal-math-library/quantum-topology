/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Quandle.Statements
import Canon.Knot.Quandle.Proofs.ReversedMirror

example : type_of% @Knot.fundamentalQuandle_reversedMirror_isIsomorphic := @Knot.fundamentalQuandle_reversedMirror_isIsomorphic_proved
#print axioms Knot.fundamentalQuandle_reversedMirror_isIsomorphic_proved
