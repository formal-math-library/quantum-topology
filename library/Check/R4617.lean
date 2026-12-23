/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.LocalObject.Statements
import Canon.FurtherNotions.LocalObject.Proofs

example : type_of% @ComparisonTheorems.LocalObject.isLocal_iff_isLocalObject := @ComparisonTheorems.LocalObject.isLocal_iff_isLocalObject_proved
#print axioms ComparisonTheorems.LocalObject.isLocal_iff_isLocalObject_proved
