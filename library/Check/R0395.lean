/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kuperberg.StateSum.Statements
import Canon.Kuperberg.StateSum.Proofs

example : type_of% @Kuperberg.isValue_iff_eq_finrank_mul_isManifoldInvariant := @Kuperberg.isValue_iff_eq_finrank_mul_isManifoldInvariant_proved
#print axioms Kuperberg.isValue_iff_eq_finrank_mul_isManifoldInvariant_proved
