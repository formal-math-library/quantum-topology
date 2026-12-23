/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.TangleForm.Statements
import Canon.Hopf.TangleForm.Proofs

example : type_of% @Hopf.isLyubashenkoValue_iff_closureBracket := @Hopf.isLyubashenkoValue_iff_closureBracket_proved
#print axioms Hopf.isLyubashenkoValue_iff_closureBracket_proved
