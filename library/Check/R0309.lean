/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.LensSpace.Statements
import Canon.Skein.LensSpace.Proofs

example : type_of% @Skein.LensSkein.span_corePow := @Skein.LensSkein.span_corePow_proved
#print axioms Skein.LensSkein.span_corePow_proved
