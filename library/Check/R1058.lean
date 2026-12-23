/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Algebra.PDG.GrothendieckGroup.Statements
import Canon.Algebra.PDG.GrothendieckGroup.Proofs

example : type_of% @PDG.grothendieckGroup_module_cyclotomic := @PDG.grothendieckGroup_module_cyclotomic_proved
#print axioms PDG.grothendieckGroup_module_cyclotomic_proved
