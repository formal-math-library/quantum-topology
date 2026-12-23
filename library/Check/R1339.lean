/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.StateSurface.Statements
import Canon.Knot.StateSurface.Proofs

example : type_of% @Knot.isEssential_allAStateSurface := @Knot.isEssential_allAStateSurface_proved
#print axioms Knot.isEssential_allAStateSurface_proved
