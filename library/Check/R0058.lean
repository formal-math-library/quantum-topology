/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.LoopTheorem.Statements
import Canon.Manifold3.LoopTheorem.Proofs

example : type_of% @Manifold3.loop_theorem := @Manifold3.loop_theorem_proved
#print axioms Manifold3.loop_theorem_proved
