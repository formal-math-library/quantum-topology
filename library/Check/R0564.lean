/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateSum.ManifoldInvariant.Statements
import Canon.StateSum.ManifoldInvariant.Proofs.ModularCategory

example : type_of% @StateSum.isManifoldInvariant_iff_eq_mul_isInvariant_neg := @StateSum.isManifoldInvariant_iff_eq_mul_isInvariant_neg_proved
#print axioms StateSum.isManifoldInvariant_iff_eq_mul_isInvariant_neg_proved
