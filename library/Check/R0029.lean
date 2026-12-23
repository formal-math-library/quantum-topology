/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LawrenceKrammer.Statements
import Canon.LawrenceKrammer.Proofs

example : type_of% @LawrenceKrammer.braidGroup_linear := @LawrenceKrammer.braidGroup_linear_proved
#print axioms LawrenceKrammer.braidGroup_linear_proved
