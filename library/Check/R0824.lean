/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GordonLitherland.Statements
import Canon.Knot.GordonLitherland.Proofs.BranchedCover

example : type_of% @Knot.exists_addEquiv_intersectionForm_eq_gordonLitherlandForm := @Knot.exists_addEquiv_intersectionForm_eq_gordonLitherlandForm_proved
#print axioms Knot.exists_addEquiv_intersectionForm_eq_gordonLitherlandForm_proved
