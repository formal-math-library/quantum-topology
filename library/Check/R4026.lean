/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherTheorems.TwistLimit.Statements
import Canon.FurtherTheorems.TwistLimit.Proofs.Idempotent

example : type_of% @FurtherTheorems.TwistLimit.twistLimit_idempotent := @FurtherTheorems.TwistLimit.twistLimit_idempotent_proved
#print axioms FurtherTheorems.TwistLimit.twistLimit_idempotent_proved
