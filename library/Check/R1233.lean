/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RelativeModular.Spherical.StateSum.Statements
import Canon.RelativeModular.Spherical.StateSum.Proofs

example : type_of% @RelativeModular.stateSum_independent := @RelativeModular.stateSum_independent_proved
#print axioms RelativeModular.stateSum_independent_proved
