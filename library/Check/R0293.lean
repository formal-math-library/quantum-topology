/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.Lamination.Statements
import Canon.MarkedSurface.Lamination.Proofs.Positivity

example : type_of% @MarkedSurface.bracelets_positive_and_natural := @MarkedSurface.bracelets_positive_and_natural_proved
#print axioms MarkedSurface.bracelets_positive_and_natural_proved
