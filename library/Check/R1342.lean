/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.StateSurface.Statements
import Canon.Knot.StateSurface.Proofs.FibreCriterion

example : type_of% @Knot.jones_coeff_eq_zero_iff_allAStateSurface_fibre := @Knot.jones_coeff_eq_zero_iff_allAStateSurface_fibre_proved
#print axioms Knot.jones_coeff_eq_zero_iff_allAStateSurface_fibre_proved
