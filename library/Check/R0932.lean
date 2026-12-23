/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.DehnNielsenBaer.Statements
import Canon.Surface.DehnNielsenBaer.Proofs

example : type_of% @Surface.toOuterMulAut_bijective := @Surface.toOuterMulAut_bijective_proved
#print axioms Surface.toOuterMulAut_bijective_proved
