/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BlobComplex.Action.Statements
import Canon.BlobComplex.Action.Proofs

example : type_of% @PLBlob.exists_homeoChains_action := @PLBlob.exists_homeoChains_action_proved
#print axioms PLBlob.exists_homeoChains_action_proved
