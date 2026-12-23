/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.GukovManolescu.Statements
import Canon.GukovManolescu.Proofs.Homogeneous

example : type_of% @GukovManolescu.exists_series_of_isHomogeneous := @GukovManolescu.exists_series_of_isHomogeneous_proved
#print axioms GukovManolescu.exists_series_of_isHomogeneous_proved
