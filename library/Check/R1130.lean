/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StringNet.GappedBoundary.Statements
import Canon.StringNet.GappedBoundary.Proofs

example : type_of% @StringNet.levinWen_gappedBoundary := @StringNet.levinWen_gappedBoundary_proved
#print axioms StringNet.levinWen_gappedBoundary_proved
