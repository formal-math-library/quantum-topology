/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.VerlindeSL.Category.Statements
import Canon.VerlindeSL.Category.Proofs

example : type_of% @VerlindeSL.kazhdan_wenzl_verlinde := @VerlindeSL.kazhdan_wenzl_verlinde_proved
#print axioms VerlindeSL.kazhdan_wenzl_verlinde_proved
