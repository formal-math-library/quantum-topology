/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.SeifertFibred.Statements
import Canon.Manifold3.SeifertFibred.Proofs

example : type_of% @Manifold3.nonempty_seifertFibration_compl_iff_isTorusKnot := @Manifold3.nonempty_seifertFibration_compl_iff_isTorusKnot_proved
#print axioms Manifold3.nonempty_seifertFibration_compl_iff_isTorusKnot_proved
