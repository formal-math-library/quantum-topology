/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.HomologyClass.Statements
import Canon.Lasagna.HomologyClass.Proofs.Decomposition

example : type_of% @Lasagna.skeinModule_decomposition := @Lasagna.skeinModule_decomposition_proved
#print axioms Lasagna.skeinModule_decomposition_proved
