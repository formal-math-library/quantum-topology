/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Solvable.Statements
import Canon.Knot.Solvable.Proofs.CassonGordonVanishing

example : type_of% @Knot.exists_isMetabolizer_hasZeroCassonGordonTau := @Knot.exists_isMetabolizer_hasZeroCassonGordonTau_proved
#print axioms Knot.exists_isMetabolizer_hasZeroCassonGordonTau_proved
