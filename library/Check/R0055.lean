/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.Incompressible.Statements
import Canon.Manifold3.Incompressible.Proofs

example : type_of% @Manifold3.loop_condition_iff_pi1_injective := @Manifold3.loop_condition_iff_pi1_injective_proved
#print axioms Manifold3.loop_condition_iff_pi1_injective_proved
