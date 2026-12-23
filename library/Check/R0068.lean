/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Structure.Statements
import Canon.Skein.Structure.Proofs.NoZeroDivisors

example : type_of% @Skein.SkeinAlgebra.noZeroDivisors_of_odd := @Skein.SkeinAlgebra.noZeroDivisors_of_odd_proved
#print axioms Skein.SkeinAlgebra.noZeroDivisors_of_odd_proved
