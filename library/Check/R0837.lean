/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.LensSpace.Statements
import Canon.Manifold3.LensSpace.Proofs.PL

example : type_of% @Manifold3.LensSpace.nonempty_homeomorph_iff_plEquiv := @Manifold3.LensSpace.nonempty_homeomorph_iff_plEquiv_proved
#print axioms Manifold3.LensSpace.nonempty_homeomorph_iff_plEquiv_proved
