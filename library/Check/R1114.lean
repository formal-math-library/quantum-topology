/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Zigzag.TwistFunctor.Statements
import Canon.Zigzag.TwistFunctor.Proofs

example : type_of% @ZigzagAlgebra.twist_faithful_braidGroup_action := @ZigzagAlgebra.twist_faithful_braidGroup_action_proved
#print axioms ZigzagAlgebra.twist_faithful_braidGroup_action_proved
