/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.DehnNielsenBaer.Statements
import Canon.Surface.DehnNielsenBaer.Proofs

example : type_of% @Surface.range_orientationPreserving_toOuterMulAut := @Surface.range_orientationPreserving_toOuterMulAut_proved
#print axioms Surface.range_orientationPreserving_toOuterMulAut_proved
