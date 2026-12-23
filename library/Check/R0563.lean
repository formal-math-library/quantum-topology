/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.StateSum.ManifoldInvariant.Statements
import Canon.StateSum.ManifoldInvariant.Proofs.DrinfeldCenter

example : type_of% @StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant := @StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant_proved
#print axioms StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant_proved
