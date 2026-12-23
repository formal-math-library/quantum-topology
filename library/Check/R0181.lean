/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BarNatan.DottedKob.Statements
import Canon.BarNatan.DottedKob.Proofs.Theorem

example : type_of% @BarNatan.dotted_khovanov := @BarNatan.dotted_khovanov_proved
#print axioms BarNatan.dotted_khovanov_proved
