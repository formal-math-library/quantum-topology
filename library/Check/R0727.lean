/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.TorusPlethysm.Statements
import Canon.Homfly.TorusPlethysm.Proofs

example : type_of% @Homfly.Annulus.pushMap_idempotentClosure_torusKnot := @Homfly.Annulus.pushMap_idempotentClosure_torusKnot_proved
#print axioms Homfly.Annulus.pushMap_idempotentClosure_torusKnot_proved
