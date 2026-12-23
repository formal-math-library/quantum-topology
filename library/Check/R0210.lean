/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KacMoody.TwoCategory.Statements
import Canon.KacMoody.TwoCategory.Proofs.CanonicalBasis

example : type_of% @KacMoody.exists_canonicalBasis_indecomposable := @KacMoody.exists_canonicalBasis_indecomposable_proved
#print axioms KacMoody.exists_canonicalBasis_indecomposable_proved
