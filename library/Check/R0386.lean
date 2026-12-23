/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LevinWen.ZModTwo.Statements
import Canon.LevinWen.ZModTwo.Proofs

example : type_of% @LevinWen.levinWen_zmodTwo_toricCode := @LevinWen.levinWen_zmodTwo_toricCode_proved
#print axioms LevinWen.levinWen_zmodTwo_toricCode_proved
