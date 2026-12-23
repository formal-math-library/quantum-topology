/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal.Statements
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal.Proofs

example : type_of% @ComodCat.exists_equiv_braidedCategory := @ComodCat.exists_equiv_braidedCategory_proved
#print axioms ComodCat.exists_equiv_braidedCategory_proved
