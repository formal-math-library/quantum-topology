/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kuperberg.Duality.Statements
import Canon.Kuperberg.Duality.Proofs

example : type_of% @Kuperberg.isValue_dual_iff := @Kuperberg.isValue_dual_iff_proved
#print axioms Kuperberg.isValue_dual_iff_proved
